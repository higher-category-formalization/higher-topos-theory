module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource

import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.InfinityConnectiveFiniteLimits
import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import HigherToposTheory.Chapter7.PointedGroupEMDefinition
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter7.BandedGerbeLemma
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource

/-! # The pointed sphere fibre of the trivial product gerbe -/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeEMAdapter
open HigherToposTheory.BandedGerbeLemma HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.PointedGroupEMDefinition HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_pointedEMIso_of_square
    {X : SSet.{u + 1}} [X.Quasicategory] {n : ℕ}
    {p q : (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌}
    (i : HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) p.val) ≅
      HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) q.val))
    (j : HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) ≅
      HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) q.val))
    (h : homMk (arrowVertexEdge p.val) ≫ j.hom = i.hom ≫ homMk (arrowVertexEdge q.val)) :
    Nonempty (HomotopyCategory.mk p ≅ HomotopyCategory.mk q) := by
  obtain ⟨i', hi'⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨j', hj'⟩ := exists_edge_of_homotopyCategory_hom j.hom
  obtain ⟨s, hs⟩ := SliceClassification.exists_square_of_comp_eq
    (arrowVertexEdge p.val) i' j' (arrowVertexEdge q.val) (by rwa [hi', hj'])
  obtain ⟨v, w, F, hF, hp, hi, hj, hq⟩ :=
    exists_edge_of_square hs.left hs.top hs.bottom hs.right
  have hv : v = p.val := (arrowVertexEquiv X).injective (SSet.yonedaEquiv.injective (by
    simpa only [← arrowVertexEdge_edge_eq] using hp.symm))
  have hw : w = q.val := (arrowVertexEquiv X).injective (SSet.yonedaEquiv.injective (by
    simpa only [← arrowVertexEdge_edge_eq] using hq.symm))
  subst v
  subst w
  have isoF : IsIso (homMk F) := by
    have hEqv : IsEquivalenceEdge (SSet.yonedaEquiv.symm F.edge) := by
      rw [isEquivalenceEdge_iff_pointwise]
      intro v
      obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      rw [hF, uncurry_curry]
      fin_cases k
      · change IsEquivalenceEdge
          (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ s)
        rw [← hs.top, IsEquivalenceEdge]
        exact isIso_homMk_of_edge_eq i' _ (by simp) (hi' ▸ inferInstance)
      · change IsEquivalenceEdge
          (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ s)
        rw [← hs.bottom, IsEquivalenceEdge]
        exact isIso_homMk_of_edge_eq j' _ (by simp) (hj' ▸ inferInstance)
    exact isIso_homMk_of_edge_eq _ F (by simp) hEqv
  -- Preserve the selected edge, so that its two components remain the given isomorphisms.
  let E' : Edge p q := Edge.mk ⟨F.edge, by
    apply (mem_eilenbergMacLaneObjects_obj_iff F.edge).2
    intro v
    obtain ⟨k, rfl⟩ : ∃ k : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ k :=
      ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
    fin_cases k
    · change IsEilenbergMacLaneObject n
          (((ihom (Δ[1] : SSet.{u + 1})).obj X).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op F.edge)
      have hk : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by decide
      rw [hk]
      change IsEilenbergMacLaneObject n ((SimplicialObject.δ ((ihom (Δ[1] : SSet.{u + 1})).obj X) (n := 0) 1) F.edge)
      rw [F.src_eq]
      exact mem_eilenbergMacLaneObjects_iff.1 p.property
    · change IsEilenbergMacLaneObject n
          (((ihom (Δ[1] : SSet.{u + 1})).obj X).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op F.edge)
      have hk : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by decide
      rw [hk]
      change IsEilenbergMacLaneObject n ((SimplicialObject.δ ((ihom (Δ[1] : SSet.{u + 1})).obj X) (n := 0) 0) F.edge)
      rw [F.tgt_eq]
      exact mem_eilenbergMacLaneObjects_iff.1 q.property⟩
    (Subtype.ext F.src_eq) (Subtype.ext F.tgt_eq)
  have hIso : IsIso (homMk E') :=
    SliceClassification.isIso_homMk_of_fullSubcategory_ι
      ⟨_, eilenbergMacLaneObjects_eq_fullSubcategory X n⟩ E'
      (isIso_homMk_of_edge_eq F _ rfl isoF)
  exact ⟨asIso (homMk E')⟩

set_option backward.isDefEq.respectTransparency false in
private def classifyingIsoOfPointedFibreIso
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {m : ℕ} {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    (T : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [T.Full] [T.Faithful]
    (em : PureProp72212Input hX m 𝒢 (T ⋙ Grp.forget _) T rfl)
    (p : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A)
    (piK : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
    (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) p.val))
      (SSet.yonedaEquiv.symm (arrowVertexEdge p.val).edge))
    (iso : (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piK.t) ≅ HomotopyCategory.mk A.val)
    (hiso :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A G.toGrp eG
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX
          (pointedObjects_source_isFinal
            ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩) P
      letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso.hom) :
    T.obj ((nerveHomotopyEquiv _).functor.obj
      ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p))) ≅ G.toGrp := by
  letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI := piK.cartSlice
  letI := piK.grpObj
  letI := grpObjOfDiscreteIso hX A G.toGrp eG
  letI : PreservesFiniteProducts (slicePullbackFibreFunctor P) :=
    preservesFiniteProducts_slicePullbackFibreFunctor hX
      (pointedObjects_source_isFinal
        ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ p.property⟩) P
  letI : (slicePullbackFibreFunctor P).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  letI := (slicePullbackFibreFunctor P).monObjObj (HomotopyCategory.mk piK.t)
  let B := T.obj ((nerveHomotopyEquiv _).functor.obj
    ((SSet.mapHomotopyCategory em.F).obj (HomotopyCategory.mk p)))
  letI := (discreteObjectsInclusion X).monObjObj B.X
  letI := (discreteObjectsInclusion X).monObjObj G.X
  let e₁ : (discreteObjectsInclusion X).obj B.X ≅
      (slicePullbackFibreFunctor P).obj (HomotopyCategory.mk piK.t) := em.fiberIso p piK P
  let e₂ : (discreteObjectsInclusion X).obj G.X ≅ HomotopyCategory.mk A.val :=
    (discreteObjectsInclusion X).mapIso eG
  have h₁ : IsMonHom e₁.hom := by
    simpa only [eqToHom_refl, Category.id_comp] using em.fiberIso_isMonHom p piK P
  have h₂ : IsMonHom e₂.hom := isMonHom_grpObjOfDiscreteIso hX A G.toGrp eG
  let h : IsMonHom iso.hom := hiso
  let e := e₁ ≪≫ iso ≪≫ e₂.symm
  have he : IsMonHom e.hom := by
    change IsMonHom (e₁.hom ≫ iso.hom ≫ e₂.inv)
    infer_instance
  exact BandedGerbeLemma.liftGrpIsoFromHomotopyCategory hX B G.toGrp e he

private abbrev shapeOfEdge {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : Edge a b) :
    ArrowShape.{u + 1} ⟶ X :=
  arrowShapeIso.hom ≫ SSet.yonedaEquiv.symm e.edge

private theorem sourcePoint_shapeOfEdge {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : Edge a b) :
    UndercategoryMappingFiber.sourcePoint ≫ shapeOfEdge e = SSet.const a := by
  apply SSet.yonedaEquiv.injective
  rw [shapeOfEdge, ← Category.assoc, sourcePoint_arrowShapeIso, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, e.src_eq, SSet.yonedaEquiv_const]

private theorem targetPoint_shapeOfEdge {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : Edge a b) :
    UndercategoryMappingFiber.targetPoint ≫ shapeOfEdge e = SSet.const b := by
  apply SSet.yonedaEquiv.injective
  rw [shapeOfEdge, ← Category.assoc, targetPoint_arrowShapeIso, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, e.tgt_eq, SSet.yonedaEquiv_const]

private theorem edgeOfArrowShape_shapeOfEdge {X : SSet.{u + 1}} {a b : X _⦋0⦌} (e : Edge a b) :
    (edgeOfArrowShape (shapeOfEdge e)).edge = e.edge := by
  rw [edgeOfArrowShape_edge, shapeOfEdge, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Equiv.apply_symm_apply]

/-- A pointed sphere fibre presentation with its specified identification as a group object. -/
structure PointedSphereFibre {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    (m : ℕ) {t K : X _⦋0⦌} (d : Edge t K) (ht : IsFinal X t)
    {A : X _⦋0⦌} (G : GrpObj (HomotopyCategory.mk A)) where
  /-- The relative sphere group in the slice over `K`. -/
  sphere : SphereHomotopyGroupData hX m K
  /-- Pullback at the specified point. -/
  pullback : SlicePullback (SSet.const t) (SSet.const K) (SSet.yonedaEquiv.symm d.edge)
  /-- Identification of the pointed fibre with the coefficient. -/
  iso : (slicePullbackFibreFunctor pullback).obj (HomotopyCategory.mk sphere.t) ≅ HomotopyCategory.mk A
  /-- The identification preserves the unit and multiplication. -/
  isMonHom :
    letI := sphere.cartSlice
    letI := sphere.grpObj
    letI := G
    letI : PreservesFiniteProducts (slicePullbackFibreFunctor pullback) :=
      preservesFiniteProducts_slicePullbackFibreFunctor hX ht pullback
    letI : (slicePullbackFibreFunctor pullback).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    letI := (slicePullbackFibreFunctor pullback).monObjObj (HomotopyCategory.mk sphere.t)
    IsMonHom iso.hom

private def PointedSphereFibre.cast {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {t K t' K' : X _⦋0⦌} {d : Edge t K} {d' : Edge t' K'}
    {ht : IsFinal X t} {ht' : IsFinal X t'} {A : X _⦋0⦌} {G : GrpObj (HomotopyCategory.mk A)}
    (hs : t = t') (hk : K = K') (hd : d.edge = d'.edge) (F : PointedSphereFibre hX m d ht G) :
    PointedSphereFibre (K := K') hX m d' ht' G := by
  subst t' K'
  have he : d = d' := SSet.Edge.ext hd
  subst d'
  exact F

private abbrev pointFinal {X : SSet.{u + 1}} {n : ℕ}
    (p : (eilenbergMacLaneObjects X n : SSet.{u + 1}) _⦋0⦌) :
    IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) p.val) :=
  pointedObjects_source_isFinal ⟨p.val, eilenbergMacLaneObjects_le_pointedObjects n _ p.property⟩

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_pointedSphereFibre_of_equiv
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {m : ℕ} {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    (T : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [T.Full] [T.Faithful]
    (em : PureProp72212Input hX m 𝒢 (T ⋙ Grp.forget _) T rfl)
    {p q : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌}
    (eqv : HomotopyCategory.mk p ≅ HomotopyCategory.mk q)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A)
    (F : PointedSphereFibre (K := (arrowEndpoint X 1).app (op ⦋0⦌) p.val)
      hX m (arrowVertexEdge p.val) (pointFinal p)
      (grpObjOfDiscreteIso hX A G.toGrp eG)) :
    Nonempty (PointedSphereFibre (K := (arrowEndpoint X 1).app (op ⦋0⦌) q.val)
      hX m (arrowVertexEdge q.val) (pointFinal q)
      (grpObjOfDiscreteIso hX A G.toGrp eG)) := by
  let e := classifyingIsoOfPointedFibreIso hX T em p A G eG F.sphere F.pullback F.iso F.isMonHom
  let eqvG := (SSet.mapHomotopyCategory em.F ⋙ (nerveHomotopyEquiv _).functor ⋙ T).mapIso eqv
  obtain ⟨pi⟩ := nonempty_sphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) q.val)
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (arrowVertexEdge q.val)
  obtain ⟨iso, hiso⟩ := exists_pointedFibreIso_of_classificationIso hX T em q A G eG (eqvG.symm ≪≫ e) pi P
  exact ⟨⟨pi, P, iso, hiso⟩⟩

private abbrev pointedEMVertexOfEdge
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {t K : X _⦋0⦌}
    (e : Edge t K) (ht : IsFinal X t) (hK : IsGerbe (m + 1) K) :
    (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨LeanFormalizations.Quasicategories.arrowVertexOfEdge e, mem_eilenbergMacLaneObjects_iff.2
    ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe e).2 ⟨ht, hK⟩)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem nonempty_pointedSphereFibre_of_pointingSquare
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {m : ℕ} {t K t' K' : X _⦋0⦌} (p : Edge t K) (q : Edge t' K')
    (ht : IsFinal X t) (hK : IsGerbe (m + 1) K)
    (ht' : IsFinal X t') (hK' : IsGerbe (m + 1) K')
    (i : HomotopyCategory.mk t ≅ HomotopyCategory.mk t')
    (j : HomotopyCategory.mk K ≅ HomotopyCategory.mk K')
    (h : homMk p ≫ j.hom = i.hom ≫ homMk q)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A)
    (F : PointedSphereFibre (K := K) hX m p ht
      (grpObjOfDiscreteIso hX A G.toGrp eG)) :
    Nonempty (PointedSphereFibre (K := K') hX m q ht'
      (grpObjOfDiscreteIso hX A G.toGrp eG)) := by
  let p₀ := pointedEMVertexOfEdge p ht hK
  let q₀ := pointedEMVertexOfEdge q ht' hK'
  let hp₀ := arrowVertexOfEdge_endpoint_zero p
  let hp₁ := arrowVertexOfEdge_endpoint_one p
  let hq₀ := arrowVertexOfEdge_endpoint_zero q
  let hq₁ := arrowVertexOfEdge_endpoint_one q
  let i₀ := eqToIso (congrArg HomotopyCategory.mk hp₀) ≪≫ i ≪≫
    eqToIso (congrArg HomotopyCategory.mk hq₀.symm)
  let j₀ := eqToIso (congrArg HomotopyCategory.mk hp₁) ≪≫ j ≪≫
    eqToIso (congrArg HomotopyCategory.mk hq₁.symm)
  have hp : (arrowVertexEdge p₀.val).edge = p.edge := arrowVertexEdge_arrowVertexOfEdge_edge p
  have hq : (arrowVertexEdge q₀.val).edge = q.edge := arrowVertexEdge_arrowVertexOfEdge_edge q
  have hp' : arrowVertexEdge p₀.val = p.ofEq hp₀.symm hp₁.symm := SSet.Edge.ext hp
  have hq' : arrowVertexEdge q₀.val = q.ofEq hq₀.symm hq₁.symm := SSet.Edge.ext hq
  have h₀ : homMk (arrowVertexEdge p₀.val) ≫ j₀.hom = i₀.hom ≫ homMk (arrowVertexEdge q₀.val) := by
    rw [hp', hq', homMk_ofEq_law, homMk_ofEq_law]
    simp only [i₀, j₀, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [reassoc_of% h]
  obtain ⟨eqv⟩ := nonempty_pointedEMIso_of_square (p := p₀) (q := q₀) i₀ j₀ h₀
  let F₀ : PointedSphereFibre hX m (arrowVertexEdge p₀.val) (pointFinal p₀)
      (grpObjOfDiscreteIso hX A G.toGrp eG) := F.cast hp₀.symm hp₁.symm hp.symm
  suffices Nonempty (PointedSphereFibre hX m (arrowVertexEdge q₀.val) (pointFinal q₀)
      (grpObjOfDiscreteIso hX A G.toGrp eG)) from ⟨this.some.cast hq₀ hq₁ hq⟩
  cases m with
  | zero =>
    obtain ⟨em⟩ := nonempty_pureProp72212GrpInput hX
    exact nonempty_pointedSphereFibre_of_equiv hX (𝟭 _) em eqv A G eG F₀
  | succ n =>
    obtain ⟨em⟩ := nonempty_pureProp72212CommGrpInput hX n
    exact nonempty_pointedSphereFibre_of_equiv hX (CommGrp.forget₂Grp _) em eqv A G eG F₀

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over any base `S`, the literal product projection of the chosen `K(G,m+1)` gives the
source vertex and group-compatible pointed sphere fibre. The section represents the inverse
image of the specified point under the product comparison. -/
theorem exists_trivialGerbeProductBanding_succ
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) (S : X _⦋0⦌)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A) :
    letI := sliceHomotopyCart hX S
    let K := abelianEMTarget hX (m + 1) G
    ∀ [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
      [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
      (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
      (adjS : IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) πS.inverseImage)
      {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
      (hlimS : IsLimitDiagram qS)
      {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
      {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
      (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hAS : A_S.val = overcategoryVertex πS₁)
      {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
      (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
      (hlim : IsLimitDiagram q)
      {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
      {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
      (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (f : (unbandedGerbes X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget X (m + 1)).app (op ⦋0⦌) f = S)
      (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S))),
      UndercategoryMappingFiber.targetPoint ≫ α = SSet.const (overcategoryVertex p₁) ∧
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt X S) _⦋0⦌) =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ α) ∧
      (unbandedGerbesIncl X (m + 1)).app (op ⦋0⦌) f =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ sectionArrow α) ∧
      Nonempty (PointedSphereFibre πS.sourceTopos m (edgeOfArrowShape α)
        (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
        (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS G).toGrp
          (constantSliceDiscreteIso πS adjS A G eG hqS hlimS hS₁ hS₂ A_S hAS))) ∧
      (let p := arrowVertexEdge (abelianEMObject hX (m + 1) G).val
       ∃ (s : Edge (overcategoryVertex (Edge.id S)) (overcategoryVertex p₁))
         (i : HomotopyCategory.mk (overcategoryVertex (Edge.id S)) ≅
           HomotopyCategory.mk (πS.inverseImage.app (op ⦋0⦌)
             ((arrowEndpoint X 0).app (op ⦋0⦌) (abelianEMObject hX (m + 1) G).val))),
         (edgeOfArrowShape α).edge = s.edge ∧
         homMk s = i.hom ≫ homMk (p.map πS.inverseImage) ≫
           (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage K)).inv ≫
           (sliceInverseImageConstantIso πS adjS hq hlim h₁ h₂).hom) := by
  intro K _ _ πS adjS qS hqS hlimS πS₁ πS₂ hS₁ hS₂ A_S hAS q hq hlim p₁ p₂ h₁ h₂
  let := sliceHomotopyCart hX S
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let p := abelianEMObject hX (m + 1) G
  let e := arrowVertexEdge p.val
  let u₀ := shapeOfEdge e
  have ht_u₀ : IsFinal X (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u₀)) := by
    rw [sourcePoint_shapeOfEdge, SSet.yonedaEquiv_const]
    exact pointFinal p
  have hK : IsGerbe (m + 1) K :=
    (isEilenbergMacLaneObject_iff.1 (isEilenbergMacLaneObject_abelianEMObject hX _ G)).2
  let hGrp := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS G).toGrp
    (constantSliceDiscreteIso πS adjS A G eG hqS hlimS hS₁ hS₂ A_S hAS)
  obtain ⟨pi⟩ := nonempty_sphereHomotopyGroupData πS.targetTopos m K
  obtain ⟨P⟩ := nonempty_slicePullback πS.targetTopos.connectivityAmbient.isCartesianFibration e
  have hF : Nonempty (PointedSphereFibre πS.targetTopos m e (pointFinal p)
      (grpObjOfDiscreteIso πS.targetTopos A G.toGrp eG)) := by
    cases m with
    | zero =>
      obtain ⟨iso, hiso⟩ := exists_pointedFibreIso_abelianEMObject_one πS.targetTopos A G eG pi P
      exact ⟨⟨pi, P, iso, hiso⟩⟩
    | succ n =>
      obtain ⟨iso, hiso⟩ := exists_pointedFibreIso_abelianEMObject πS.targetTopos n A G eG pi P
      exact ⟨⟨pi, P, iso, hiso⟩⟩
  obtain ⟨F⟩ := hF
  let Fu : PointedSphereFibre πS.targetTopos m (edgeOfArrowShape u₀) ht_u₀
      (grpObjOfDiscreteIso πS.targetTopos A G.toGrp eG) := F.cast
    (by rw [sourcePoint_shapeOfEdge, SSet.yonedaEquiv_const])
    (by rw [targetPoint_shapeOfEdge, SSet.yonedaEquiv_const])
    (edgeOfArrowShape_shapeOfEdge e).symm
  let := sliceHomotopyCart πS.sourceTopos
    (πS.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u₀)))
  let := grpObjOfDiscreteIso hX A G.toGrp eG
  let e' := (edgeOfArrowShape u₀).map πS.inverseImage
  obtain ⟨P'⟩ := nonempty_slicePullback πS.sourceTopos.connectivityAmbient.isCartesianFibration e'
  obtain ⟨iso', hiso'⟩ := exists_pointIso_inverseImage πS u₀ ht_u₀ A
    Fu.sphere Fu.pullback Fu.iso Fu.isMonHom P'
  let pi' := sphereHomotopyGroupData_inverseImage πS Fu.sphere
  let c := sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂ ≪≫
    eqToIso (congrArg HomotopyCategory.mk hAS.symm)
  have hF' : Nonempty (PointedSphereFibre πS.sourceTopos m e'
      (isFinal_inverseImage πS ht_u₀) hGrp) := by
    dsimp only [hGrp]
    rw [grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A G eG hqS hlimS hS₁ hS₂ A_S hAS]
    refine ⟨⟨pi', P', iso' ≪≫ c, ?_⟩⟩
    let := pi'.cartSlice
    let := pi'.grpObj
    let : PreservesFiniteProducts (slicePullbackFibreFunctor P') :=
      preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos (isFinal_inverseImage πS ht_u₀) P'
    let : (slicePullbackFibreFunctor P').Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let := (slicePullbackFibreFunctor P').monObjObj (HomotopyCategory.mk pi'.t)
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory πS.inverseImage) :=
      preservesFiniteProducts_inverseImage πS
    let : (SSet.mapHomotopyCategory πS.inverseImage).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let := (SSet.mapHomotopyCategory πS.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
    let : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    have hc : IsMonHom c.hom := by
      suffices ∀ (v : (sliceAt X S) _⦋0⦌) (hv : v = overcategoryVertex πS₁),
          letI : GrpObj (HomotopyCategory.mk v) := hv.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
          IsMonHom ((sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂ ≪≫
            eqToIso (congrArg HomotopyCategory.mk hv.symm)).hom) from this A_S.val hAS
      rintro _ rfl
      simp only [eqToIso_refl, Iso.trans_refl]
      exact isMonHom_sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂
    have hi : IsMonHom iso'.hom := hiso'
    change IsMonHom (iso'.hom ≫ c.hom)
    infer_instance
  let F' : PointedSphereFibre πS.sourceTopos m (e.map πS.inverseImage)
      (isFinal_inverseImage πS (pointFinal p)) hGrp :=
    hF'.some.cast (d := e')
      (congrArg (πS.inverseImage.app (op ⦋0⦌))
        ((congrArg SSet.yonedaEquiv (sourcePoint_shapeOfEdge e)).trans (SSet.yonedaEquiv_const _)))
      (congrArg (πS.inverseImage.app (op ⦋0⦌))
        ((congrArg SSet.yonedaEquiv (targetPoint_shapeOfEdge e)).trans (SSet.yonedaEquiv_const _)))
      (congrArg (πS.inverseImage.app (op ⦋1⦌)) (edgeOfArrowShape_shapeOfEdge e))
  obtain ⟨s, i, f, hS, hs, hslice, hf⟩ :=
    exists_trivialGerbeProductSource hX e (pointFinal p) hK πS adjS hq hlim h₁ h₂
  let j := (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage K)).symm ≪≫
    sliceInverseImageConstantIso πS adjS hq hlim h₁ h₂
  have hProd : IsGerbe (m + 1) (overcategoryVertex p₁) := by
    obtain ⟨hn, hc⟩ := isGerbe_inverseImage πS hK
    exact ⟨(isTruncatedObject_iff_of_iso j _).1 hn,
      πS.sourceTopos.connectivityAmbient.isNConnectiveObject_of_iso j hc⟩
  obtain ⟨Fₛ⟩ := nonempty_pointedSphereFibre_of_pointingSquare πS.sourceTopos (e.map πS.inverseImage) s
    (isFinal_inverseImage πS (pointFinal p)) (isGerbe_inverseImage πS hK)
    (isFinal_overcategoryVertex_id S) hProd i.symm j
    (by rw [hs, Iso.symm_hom, Iso.inv_hom_id_assoc]; rfl) A_S (commGrpInverseImage πS G)
    (constantSliceDiscreteIso πS adjS A G eG hqS hlimS hS₁ hS₂ A_S hAS) F'
  let α := shapeOfEdge s
  have hα₀ := sourcePoint_shapeOfEdge s
  have hα₁ := targetPoint_shapeOfEdge s
  refine ⟨f, hS, α, hα₀, hα₁, ?_, ?_, ?_, s, i, edgeOfArrowShape_shapeOfEdge s, hs⟩
  · rwa [hα₁, SSet.yonedaEquiv_const]
  · rw [sectionArrow, ← Category.assoc, hα₁, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact hf
  · exact ⟨Fₛ.cast
      (by rw [hα₀, SSet.yonedaEquiv_const])
      (by rw [hα₁, SSet.yonedaEquiv_const])
      (edgeOfArrowShape_shapeOfEdge s).symm⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over any base `S`, the literal product projection of the chosen `K(G,m+2)` gives the
source vertex, section and group-compatible pointed sphere fibre for the canonical comparison. -/
theorem exists_trivialGerbeProductBanding
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) (S : X _⦋0⦌)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (G : CommGrp (discreteObjectsCategory X)) (eG : G.X ≅ HomotopyCategory.mk A) :
    letI := sliceHomotopyCart hX S
    let K := abelianEMTarget hX (m + 2) G
    ∀ [CartesianMonoidalCategory (discreteObjectsCategory (sliceAt X S))]
      [BraidedCategory (discreteObjectsCategory (sliceAt X S))]
      (πS : GeometricMorphism.{u, u + 1} (sliceAt X S) X)
      (adjS : IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) πS.inverseImage)
      {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
      (hlimS : IsLimitDiagram qS)
      {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
      {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
      (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (A_S : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hAS : A_S.val = overcategoryVertex πS₁)
      {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
      (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const S) (SSet.const K))
      (hlim : IsLimitDiagram q)
      {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) S}
      {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) K}
      (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q),
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (f : (unbandedGerbes X (m + 2) : SSet.{u + 1}) _⦋0⦌)
      (hS : (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f = S)
      (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S))),
      UndercategoryMappingFiber.targetPoint ≫ α = SSet.const (overcategoryVertex p₁) ∧
      (hS ▸ unbandedGerbeSliceVertex f : (sliceAt X S) _⦋0⦌) =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ α) ∧
      (unbandedGerbesIncl X (m + 2)).app (op ⦋0⦌) f =
        SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ sectionArrow α) ∧
      Nonempty (PointedSphereFibre πS.sourceTopos (m + 1) (edgeOfArrowShape α)
        (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S)
        (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS G).toGrp
          (constantSliceDiscreteIso πS adjS A G eG hqS hlimS hS₁ hS₂ A_S hAS))) := by
  intro K _ _ πS adjS qS hqS hlimS πS₁ πS₂ hS₁ hS₂ A_S hAS q hq hlim p₁ p₂ h₁ h₂
  obtain ⟨f, hS, α, hα₀, hα₁, hu, hf, D, -⟩ :=
    exists_trivialGerbeProductBanding_succ hX (m + 1) S A G eG πS adjS
      hqS hlimS hS₁ hS₂ A_S hAS hq hlim h₁ h₂
  exact ⟨f, hS, α, hα₀, hα₁, hu, hf, D⟩

end

end HigherToposTheory.RelativeBandFunctor
