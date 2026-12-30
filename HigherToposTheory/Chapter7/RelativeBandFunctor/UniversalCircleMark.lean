module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import HigherToposTheory.Chapter7.ReflectiveTopos
import all HigherToposTheory.Chapter7.BandedGerbeEMAdapter
import all HigherToposTheory.Chapter7.BandedGerbeLemma
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.AbelianSheafCohomology
import all HigherToposTheory.Chapter7.GerbeObstruction.ExistenceAndPullback
import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbeMark
import all HigherToposTheory.Chapter7.BandedGerbeBaseChange
import all HigherToposTheory.Chapter7.BandedGerbeFixedBandBridge
import all HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws

import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor.FinalConstantProjection

/-! # The universal circle banding in HTT 7.2.2.26, pp. 734–735

Pulling the point of `K(A,2)` back along itself gives `K(A,1)`. Evaluate its circle group
at a point and compare this fibre with the original group over the final total space.
-/
open HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeEMAdapter HigherToposTheory.BandedGerbeLemma
open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  (A : CommGrp (discreteObjectsCategory X))

private theorem finalProjectionEquiv {Y : SSet.{u + 1}} [Y.Quasicategory] {t : Y _⦋0⦌}
    (ht : IsFinal Y t) :
    SimplicialMap.IsCategoricalEquivalence
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ Y)) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
    (categoricalEquivalence_of_rlp_monomorphisms (by
      rw [← trivialKanFibrations_eq_rlp_monomorphisms]
      exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht))

include hX in
omit [CartesianMonoidalCategory X.HomotopyCategory] [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)] in
private theorem existsFibreMorphism {t S : X _⦋0⦌} (d : Edge t S) (ht : IsFinal X t) :
    ∃ (P : SlicePullback (SSet.const t) (SSet.const S) (SSet.yonedaEquiv.symm d.edge))
      (φ : GeometricMorphism.{u, u + 1} X (sliceAt X S)),
      φ.inverseImage = P.functor ≫ simplicialOvercategoryProjection (SSet.const t) := by
  let : (sliceAt X t).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨P, ψ, hψ⟩ := hX.exists_slicePullback_geometricMorphism d
  obtain ⟨π, adj, -⟩ := hX.exists_geometricMorphism_slice t
  let ρ : GeometricMorphism.{u, u + 1} X (sliceAt X t) :=
    ⟨hX, π.sourceTopos, π.inverseImage, _, adj,
      isLeftExact_of_isCategoricalEquivalence (finalProjectionEquiv ht)⟩
  exact ⟨P, ρ.comp ψ, congrArg (· ≫ ρ.inverseImage) hψ⟩

set_option backward.isDefEq.respectTransparency false in
omit [CartesianMonoidalCategory X.HomotopyCategory] in
private theorem loopIso :
    let p := abelianEMObject hX 2 A
    let d := evaluatedEdge p.val
    ∀ (P : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) p.val))
      (SSet.const (abelianEMTarget hX 2 A)) (SSet.yonedaEquiv.symm d.edge)),
    Nonempty (HomotopyCategory.mk (abelianEMTarget hX 1 A) ≅
      P.fibreFunctor.obj (HomotopyCategory.mk (overcategoryVertex d))) := by
  intro p d P
  let g := overcategoryVertex d
  obtain ⟨_, _, _, hs, hsq⟩ := isLoopObject_iff.1 (isLoopObject_eilenbergMacLaneLoop hX 1 p)
  have hP : IsSquareWithSides (P.objectSquare g)
      (overVertexEdgeStruct _ (P.functor.app (op ⦋0⦌) g))
      ((P.edge g).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex d)) d d :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor g, (P.objectSquare_zero g).symm,
      (P.objectSquare_one g).symm,
      (congrArg SSet.yonedaEquiv.symm (overVertexEdgeStruct_overcategoryVertex d).symm).trans
        (P.yonedaEquiv_symm_overVertexEdgeStruct g)⟩
  obtain ⟨i⟩ := nonempty_iso_of_isPullbackSquares hs (P.isPullbackSquare_objectSquare g) hsq hP
  obtain ⟨e⟩ := (areHomotopic_abelianClassifyingMap_loop_succ hX 0).nonempty_iso_app (nerveVertex A)
  exact ⟨(SSet.mapHomotopyCategory (eilenbergMacLaneObjectsTarget X 1)).mapIso e.symm ≪≫ i⟩

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem circleFibre {L : X _⦋0⦌} (hL : IsGerbe 1 L)
    (j : HomotopyCategory.mk (abelianEMTarget hX 1 A) ≅ HomotopyCategory.mk L)
    (D : SphereHomotopyGroupData hX 0 L) :
    letI := D.cartSlice
    letI := D.grpObj
    letI := grpObjOfDiscreteIso hX (HomotopyCategory.objEquiv A.X) A.toGrp (Iso.refl _)
    ∃ (s : X _⦋0⦌) (e : Edge s L) (hs : IsFinal X s)
      (Q : SlicePullback (SSet.const s) (SSet.const L) (SSet.yonedaEquiv.symm e.edge))
      (i : Q.fibreFunctor.obj (HomotopyCategory.mk D.t) ≅
        HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val),
      letI : PreservesFiniteProducts Q.fibreFunctor :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX hs Q
      letI : Q.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := Q.fibreFunctor.monObjObj (HomotopyCategory.mk D.t)
      IsMonHom i.hom := by
  let p := abelianEMObject hX 1 A
  let d := arrowVertexEdge p.val
  let A₀ := HomotopyCategory.objEquiv A.X
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (homMk d ≫ j.hom)
  have hK : IsGerbe 1 (abelianEMTarget hX 1 A) :=
    (isEilenbergMacLaneObject_iff.1 (isEilenbergMacLaneObject_abelianEMObject hX 1 A)).2
  obtain ⟨π⟩ := nonempty_sphereHomotopyGroupData hX 0 (abelianEMTarget hX 1 A)
  obtain ⟨P⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration d
  obtain ⟨i, hi⟩ := exists_pointedFibreIso_abelianEMObject_one hX A₀ A (Iso.refl _) π P
  have ht := pointFinal p
  obtain ⟨B⟩ := nonempty_pointedSphereFibre_of_pointingSquare hX d e ht hK ht hL
    (Iso.refl _) j (by rw [Iso.refl_hom, Category.id_comp, he]) A₀ A (Iso.refl _) ⟨π, P, i, hi⟩
  let q := pointedEMVertexOfEdge e ht hL
  obtain ⟨em⟩ := nonempty_pureProp72212GrpInput hX
  have B' : PointedSphereFibre hX 0 (arrowVertexEdge q.val) (pointFinal q)
      (grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)) :=
    B.cast (arrowVertexOfEdge_endpoint_zero e).symm (arrowVertexOfEdge_endpoint_one e).symm
      (arrowVertexEdge_arrowVertexOfEdge_edge e).symm
  let k := classifyingIsoOfPointedFibreIso hX (𝟭 _) em q A₀ A (Iso.refl _)
    B'.sphere B'.pullback B'.iso B'.isMonHom
  have hq : (arrowEndpoint X 1).app (op ⦋0⦌) q.val = L := arrowVertexOfEdge_endpoint_one e
  revert D
  rw [← hq]
  intro D
  obtain ⟨Q⟩ := nonempty_slicePullback hX.connectivityAmbient.isCartesianFibration (arrowVertexEdge q.val)
  obtain ⟨i', hi'⟩ := exists_pointedFibreIso_of_classificationIso hX (𝟭 _) em q A₀ A (Iso.refl _) k D Q
  exact ⟨_, arrowVertexEdge q.val, pointFinal q, Q, i', hi'⟩

end

private abbrev src {Y : SSet.{u + 1}} (y : Y _⦋0⦌) : sliceAt Y y ⟶ Y :=
  simplicialOvercategoryProjection (SSet.const y)

private abbrev fibreMap {X : SSet.{u + 1}} {t S : X _⦋0⦌} {d : Edge t S}
    (P : SlicePullback (SSet.const t) (SSet.const S) (SSet.yonedaEquiv.symm d.edge)) :=
  P.functor ≫ src t

section

variable {X : SSet.{u + 1}} [X.Quasicategory] {t S : X _⦋0⦌} {d : Edge t S}
  (P : SlicePullback (SSet.const t) (SSet.const S) (SSet.yonedaEquiv.symm d.edge))
  (g : (sliceAt X S) _⦋0⦌) {s : X _⦋0⦌}
  {e : Edge s ((fibreMap P).app (op ⦋0⦌) g)}
  (Q : SlicePullback (SSet.const s) (SSet.const ((fibreMap P).app (op ⦋0⦌) g))
    (SSet.yonedaEquiv.symm e.edge))

omit [X.Quasicategory] in
private theorem sourceEq (w : (sliceAt (sliceAt X S) g) _⦋0⦌) :
    (src ((fibreMap P).app (op ⦋0⦌) g)).app (op ⦋0⦌)
      ((pointSliceMap (fibreMap P) g).app (op ⦋0⦌) w) =
      (fibreMap P).app (op ⦋0⦌) ((src g).app (op ⦋0⦌) w) :=
  ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection (fibreMap P) g) (op ⦋0⦌)) w

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isIso_fibreProjection (hs : IsFinal X s)
    (hg : IsFinal X ((src S).app (op ⦋0⦌) g))
    (w : (sliceAt (sliceAt X S) g) _⦋0⦌) :
    IsIso (homMk (Q.edge ((pointSliceMap (fibreMap P) g).app (op ⦋0⦌) w)) ≫
      eqToHom (congrArg HomotopyCategory.mk (sourceEq P g w)) ≫
      homMk (P.edge ((src g).app (op ⦋0⦌) w))) := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let F := fibreMap P
  let z := (pointSliceMap F g).app (op ⦋0⦌) w
  let a := overVertexEdgeStruct g w
  have hz : (overVertexEdgeStruct _ z).edge = (a.map F).edge := by
    have : z = overcategoryVertex (a.map F) := by
      unfold z
      conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct g w]
      exact pointSliceMap_overcategoryVertex F a
    rw [this, overVertexEdgeStruct_overcategoryVertex]
  let b := (Q.edge z).ofEq rfl (sourceEq P g w)
  have hQ : IsSquareWithSides (Q.objectSquare z)
      (overVertexEdgeStruct s (Q.functor.app (op ⦋0⦌) z)) b e (a.map F) :=
    ⟨Q.yonedaEquiv_symm_overVertexEdgeStruct_functor z, (Q.objectSquare_zero z).symm,
      (Q.objectSquare_one z).symm, (congrArg SSet.yonedaEquiv.symm hz.symm).trans
        (Q.yonedaEquiv_symm_overVertexEdgeStruct z)⟩
  obtain ⟨l, hl⟩ := exists_edge_of_homotopyCategory_hom (homMk e ≫ homMk (P.edge g))
  obtain ⟨_, r, hpb, hsq, hr⟩ := GerbeObstructionConstruction.exists_paste_with_top (Q.isPullbackSquare_objectSquare z)
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm a.edge)))
    hQ (BandedRelativeGerbe.slicePullback_isSquareWithSides_morphismSquare_swap P a) hl.symm
  obtain ⟨ts⟩ := ((SimplicialMap.isHFinal_iff_isFinal s).2 hs).isTerminal_homotopyCategory
  obtain ⟨tg⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hg).isTerminal_homotopyCategory
  have hi := SliceClassification.isIso_top_of_isPullbackSquare hsq hpb (isIso_of_isTerminal ts tg _)
  rw [← hr] at hi
  unfold b at hi
  rw [← GerbeObstructionConstruction.homMk_ofEq, eqToHom_refl, Category.id_comp, Category.assoc] at hi
  exact hi

set_option backward.isDefEq.respectTransparency false in
private def fibreProjectionIso (hs : IsFinal X s) (hg : IsFinal X ((src S).app (op ⦋0⦌) g)) :
    SSet.mapHomotopyCategory (pointSliceMap (fibreMap P) g) ⋙ Q.fibreFunctor ≅
      SSet.mapHomotopyCategory (src g) ⋙ SSet.mapHomotopyCategory (src S) := by
  let F := fibreMap P
  let Z := pointSliceMap F g
  let J := SSet.mapHomotopyCategory (src g)
  let H := SSet.mapHomotopyCategory Z
  let c (w : (sliceAt (sliceAt X S) g) _⦋0⦌) :=
    eqToHom (congrArg HomotopyCategory.mk (sourceEq P g w))
  let k (w : (sliceAt (sliceAt X S) g) _⦋0⦌) := homMk (Q.edge (Z.app (op ⦋0⦌) w)) ≫
    c w ≫ homMk (P.edge ((src g).app (op ⦋0⦌) w))
  have hk (w) : IsIso (k w) := isIso_fibreProjection P g Q hs hg w
  refine NatIso.ofComponents (fun W ↦ asIso (k (HomotopyCategory.objEquiv W))) ?_
  intro U V f
  let a := HomotopyCategory.objEquiv U
  let b := HomotopyCategory.objEquiv V
  change Q.fibreFunctor.map (H.map f) ≫ k b = k a ≫ (SSet.mapHomotopyCategory (src S)).map (J.map f)
  have hh : (SSet.mapHomotopyCategory (src (F.app (op ⦋0⦌) g))).map (H.map f) ≫ c b =
      c a ≫ P.fibreFunctor.map (J.map f) := by
    have h := pointSliceMap_projection_map F g (u := a) (v := b) f
    apply (Iso.eq_comp_inv (eqToIso (congrArg HomotopyCategory.mk (sourceEq P g b)))).mp
    rw [Category.assoc]
    exact h
  let I := SSet.mapHomotopyCategory (src (F.app (op ⦋0⦌) g))
  let R := SSet.mapHomotopyCategory (src S)
  let q (w) := homMk (Q.edge (Z.app (op ⦋0⦌) w))
  let p (w) := homMk (P.edge ((src g).app (op ⦋0⦌) w))
  have nQ : Q.fibreFunctor.map (H.map f) ≫ q b = q a ≫ I.map (H.map f) :=
    slicePullback_homMk_edge_naturality Q (a := Z.app (op ⦋0⦌) a) (b := Z.app (op ⦋0⦌) b) (H.map f)
  have nP : P.fibreFunctor.map (J.map f) ≫ p b = p a ≫ R.map (J.map f) :=
    slicePullback_homMk_edge_naturality P (a := (src g).app (op ⦋0⦌) a)
      (b := (src g).app (op ⦋0⦌) b) (J.map f)
  change Q.fibreFunctor.map (H.map f) ≫ q b ≫ c b ≫ p b = (q a ≫ c a ≫ p a) ≫ R.map (J.map f)
  rw [← Category.assoc, nQ, Category.assoc, ← Category.assoc _ (c b), hh,
    Category.assoc, nP, Category.assoc, Category.assoc]

end

private theorem doubleProjectionEquivalence {X : SSet.{u + 1}} [X.Quasicategory]
    {S : X _⦋0⦌} {g : (sliceAt X S) _⦋0⦌} (hg : IsFinal X ((src S).app (op ⦋0⦌) g)) :
    (SSet.mapHomotopyCategory (src g) ⋙ SSet.mapHomotopyCategory (src S)).IsEquivalence := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceAt (sliceAt X S) g).Quasicategory := quasicategory_simplicialOvercategory _
  rw [← mapHomotopyCategory_comp_law, ← pointSliceMap_projection (src S) g,
    mapHomotopyCategory_comp_law]
  have hp := (isRightFibration_simplicialOvercategoryProjection
    (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).trivialKanFibrations_pointSliceMap g
  have he : SimplicialMap.IsCategoricalEquivalence (pointSliceMap (src S) g) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      (categoricalEquivalence_of_rlp_monomorphisms (by
        rw [← trivialKanFibrations_eq_rlp_monomorphisms]
        exact hp))
  have := he.isEquivalence_mapHomotopyCategory
  have := (finalProjectionEquiv hg).isEquivalence_mapHomotopyCategory
  infer_instance

/-- Evaluate a group through two product-preserving functors. A natural comparison
with the total projection makes the resulting coefficient map multiplicative. -/
private theorem coefficientMul {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D] [CartesianMonoidalCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [PreservesFiniteProducts F] [PreservesFiniteProducts G]
    {H : C ⥤ E} (α : F ⋙ G ≅ H) {M : C} {Z : E} [GrpObj M] [GrpObj Z]
    (i : G.obj (F.obj M) ≅ Z)
    (hi :
      letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := F.monObjObj M
      letI := G.monObjObj (F.obj M)
      IsMonHom i.hom) (W : C) (a b : W ⟶ M) :
    H.map (a * b) ≫ (α.symm.app M ≪≫ i).hom =
      (H.map a ≫ (α.symm.app M ≪≫ i).hom) * (H.map b ≫ (α.symm.app M ≪≫ i).hom) := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : G.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := F.monObjObj M
  let := G.monObjObj (F.obj M)
  change H.map (a * b) ≫ α.inv.app M ≫ i.hom =
    (H.map a ≫ α.inv.app M ≫ i.hom) * (H.map b ≫ α.inv.app M ≫ i.hom)
  simp only [← Category.assoc, α.inv.naturality, Functor.comp_map]
  have mul : G.map (F.map (a * b)) ≫ i.hom =
      (G.map (F.map a) ≫ i.hom) * (G.map (F.map b) ≫ i.hom) := by
    rw [functor_map_mul_of_preservesFiniteProducts F, functor_map_mul_of_preservesFiniteProducts G,
      MonObj.mul_comp]
  simp only [Category.assoc, mul, MonObj.comp_mul]

section

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  (A : CommGrp (discreteObjectsCategory X))

private structure CirclePresentation (S : X _⦋0⦌) (g : (sliceAt X S) _⦋0⦌) where
  sphere : SphereHomotopyGroupData (isInfinityTopos_simplicialOvercategory hX S) 0 g
  final : IsFinal X ((src S).app (op ⦋0⦌) g)
  iso : (SSet.mapHomotopyCategory (src g) ⋙ SSet.mapHomotopyCategory (src S)).obj
    (HomotopyCategory.mk sphere.t) ≅ HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
  mul :
    let H := SSet.mapHomotopyCategory (src g) ⋙ SSet.mapHomotopyCategory (src S)
    letI := sphere.cartSlice
    letI := sphere.grpObj
    letI := grpObjOfDiscreteIso hX (HomotopyCategory.objEquiv A.X) A.toGrp (Iso.refl _)
    ∀ W (a b : W ⟶ HomotopyCategory.mk sphere.t),
      H.map (a * b) ≫ iso.hom = (H.map a ≫ iso.hom) * (H.map b ≫ iso.hom)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem circlePresentationAtPoint :
    let p := abelianEMObject hX 2 A
    let g := overcategoryVertex (evaluatedEdge p.val)
    IsGerbe 1 g ∧ Nonempty (CirclePresentation hX A (abelianEMTarget hX 2 A) g) := by
  intro p g
  let S := abelianEMTarget hX 2 A
  let d := evaluatedEdge p.val
  have ht := pointFinal p
  have hg : IsFinal X ((src S).app (op ⦋0⦌) g) := by
    change IsFinal X ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) (overcategoryVertex d))
    rw [simplicialOvercategoryProjection_overcategoryVertex]
    exact ht
  have hd : LeanFormalizations.Quasicategories.arrowVertexOfEdge d = p.val := by
    apply arrowVertex_ext
    exact (BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge d).trans
      ((ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p.val).trans (arrowVertexEdge_edge_eq p.val).symm)
  have hrel := isRelativeNGerbe_of_isEilenbergMacLaneObject hX 1 d
    (by rw [hd]; exact isEilenbergMacLaneObject_abelianEMObject hX 2 A)
  have hgerbe : IsGerbe 1 g := by
    let d' := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm d.edge))
    have heq : d'.edge = d.edge := Equiv.apply_symm_apply SSet.yonedaEquiv d.edge
    exact (isGerbe_overcategoryVertex_iff hX d 1).2
      ⟨(isTruncatedMorphism_iff_of_edge_eq heq).1 hrel.2, (isNConnective_iff_of_edge_eq heq _).1 hrel.1⟩
  refine ⟨hgerbe, ?_⟩
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨P, ψ, hψ⟩ := existsFibreMorphism hX d ht
  change ψ.inverseImage = fibreMap P at hψ
  let φ : GeometricMorphism.{u, u + 1} X (sliceAt X S) :=
    ⟨hX, isInfinityTopos_simplicialOvercategory hX S, ψ.pushforward, fibreMap P,
      hψ ▸ ψ.adjunction, hψ ▸ ψ.leftExact⟩
  let L := (fibreMap P).app (op ⦋0⦌) g
  let := sliceHomotopyCart hX L
  obtain ⟨D⟩ := nonempty_sphereHomotopyGroupData φ.targetTopos 0 g
  let D' := sphereHomotopyGroupData_inverseImage φ D
  obtain ⟨j⟩ := loopIso hX A P
  obtain ⟨s, e, hs, Q, i, hi⟩ := circleFibre hX A (isGerbe_inverseImage φ hgerbe) j D'
  let F := SSet.mapHomotopyCategory (pointSliceMap (fibreMap P) g)
  let α := fibreProjectionIso P g Q hs hg
  let := D.cartSlice
  let := D.grpObj
  let := grpObjOfDiscreteIso hX (HomotopyCategory.objEquiv A.X) A.toGrp (Iso.refl _)
  let : PreservesFiniteProducts F := preservesFiniteProducts_pointSliceMap_inverseImage φ g
  let : PreservesFiniteProducts Q.fibreFunctor := preservesFiniteProducts_slicePullbackFibreFunctor hX hs Q
  exact ⟨⟨D, hg, α.symm.app (HomotopyCategory.mk D.t) ≪≫ i,
    coefficientMul F Q.fibreFunctor α (M := HomotopyCategory.mk D.t) i hi⟩⟩

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.26 (2), the geometric circle mark of the original point of `K(A,2)`.
The last existential is the geometric witness for the circle classifier. Its two product
cones and banding are the target inputs of the degree-one comparison in 7.2.2.25.
No commutativity assertion about a general one-gerbe is needed. -/
public theorem exists_universalCircleMark :
    let A₀ := HomotopyCategory.objEquiv A.X
    letI := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
    ∃ (f : (unbandedGerbes X 1 : SSet.{u + 1}) _⦋0⦌)
      (ν : HomotopyCategory.mk ((relativeCircleApexMap hX).app (op ⦋0⦌) f) ⟶ HomotopyCategory.mk A₀.val),
    (unbandedGerbesIncl X 1).app (op ⦋0⦌) f = (abelianEMObject hX 2 A).val ∧
    (unbandedGerbesTarget X 1).app (op ⦋0⦌) f = abelianEMTarget hX 2 A ∧
    let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
    let g := unbandedGerbeSliceVertex f
    letI := sliceHomotopyCart hX S
    letI : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
    ∃ (qS : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ X)
      (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A₀.val))
      (hlS : IsLimitDiagram qS)
      (pS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) S)
      (rS : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qS)) A₀.val)
      (hpS : SSet.yonedaEquiv.symm pS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
      (hrS : SSet.yonedaEquiv.symm rS.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
      (B : (truncatedObjects 0 (sliceAt X S) : SSet.{u + 1}) _⦋0⦌)
      (hB : B.val = overcategoryVertex pS),
    letI : GrpObj (HomotopyCategory.mk B.val) := hB.symm ▸ constantSliceGrpObj hqS hlS hpS hrS
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ sliceAt X S)
      (hq : simplicialJoinInr _ _ ≫ q =
        coprod.desc (SSet.const g) (SSet.const B.val))
      (hl : IsLimitDiagram q)
      (p : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) g)
      (r : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) B.val)
      (hp : SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
      (hr : SSet.yonedaEquiv.symm r.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
      (bnd : GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) 0
        g B hq hl hp hr),
      ν = circleMarkOfBanding hX f B hq hl hp hr bnd
        (eqToHom (congrArg HomotopyCategory.mk (congrArg
          ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)) hB)) ≫
          eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex pS)) ≫
            homMk rS) := by
  intro A₀
  obtain ⟨h, ⟨R⟩⟩ := circlePresentationAtPoint hX A
  obtain ⟨f, hS, hg, hf⟩ := exists_unbandedGerbeOfSlice hX h
  have hArrow : (unbandedGerbesIncl X 1).app (op ⦋0⦌) f = (abelianEMObject hX 2 A).val := by
    rw [hf]
    apply arrowVertex_ext
    rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex,
      ArrowHomotopyComparison.evaluatedEdge_edge_uncurry, arrowVertexEdge_edge_eq]
    rfl
  let S := (unbandedGerbesTarget X 1).app (op ⦋0⦌) f
  let g := unbandedGerbeSliceVertex f
  have transfer {Y : X _⦋0⦌} (e : S = Y) (y : (sliceAt X Y) _⦋0⦌)
      (hy : (e ▸ g : (sliceAt X Y) _⦋0⦌) = y)
      (r : CirclePresentation hX A Y y) : Nonempty (CirclePresentation hX A S g) := by
    subst Y y
    exact ⟨r⟩
  obtain ⟨D⟩ := transfer hS _ hg R
  let := sliceHomotopyCart hX S
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX A₀ A.toGrp (Iso.refl _)
  obtain ⟨π, adj, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlS, pS, rS, hpS, hrS⟩ := exists_binaryProductCone hX S A₀.val
  let B := constantSliceTruncatedVertex π adj A₀ hqS hlS hpS hrS
  have hB := constantSliceTruncatedVertex_val π adj A₀ hqS hlS hpS hrS
  obtain ⟨q, hq, hl, p, r, hp, hr⟩ := exists_binaryProductCone π.sourceTopos g B.val
  let H := SSet.mapHomotopyCategory (src g) ⋙ SSet.mapHomotopyCategory (src S)
  have : H.IsEquivalence := doubleProjectionEquivalence D.final
  obtain ⟨bnd⟩ := geometricBanding hX 0 A D.sphere D.iso.hom
    (fun W ↦ D.iso.homToEquiv.bijective.comp
      (Functor.FullyFaithful.ofFullyFaithful H).homEquiv.bijective)
    D.mul hqS hlS hpS hrS B hB hq hl hp hr
  exact ⟨f, _, hArrow, hS, qS, hqS, hlS, pS, rS, hpS, hrS, B, hB,
    q, hq, hl, p, r, hp, hr, bnd, rfl⟩

end

end

end HigherToposTheory.RelativeBandFunctor
