module

public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter7.CellLikeArbitraryBaseConverse
public import HigherToposTheory.Chapter7.CellLikeProperMorphisms
public import HigherToposTheory.Chapter5.SliceAdjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

import HigherToposTheory.Chapter4.FixedTargetSliceComparison
import HigherToposTheory.Chapter5.ExponentialAdjunctions
import HigherToposTheory.Chapter6.HomotopyGroupMaps
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CategoricalInverses
import HigherToposTheory.Chapter6.SliceTautologicalArrow
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import LeanFormalizations.Quasicategories.FinalObjects
import HigherToposTheory.Chapter6.YonedaPullbackDetection
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct

/-!
# Unit comparisons on slices

The slice adjunction of a geometric morphism computes its direct image by pullback
along the ambient unit. Proper base change intertwines the actual units on the
homotopy categories. Together with étale descent and a colimit test, these are parts
of the slice argument for [HTT Remark 7.3.6.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801)
in [Kremer–Volpe, Theorem 3.11](https://arxiv.org/html/2510.24629v2#S3).
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint)
open HigherToposTheory.CellLikeProperMorphisms HigherToposTheory.CellLikeToposFibres
open HigherToposTheory.CellLikeSliceShapeEquivalence HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms HigherToposTheory.SliceClassification
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.CellLikeSelfIndexingUnit

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

section SliceUnit

variable {X Y : SSet.{u + 1}}

/-- The adjunction on homotopy categories for the native slice geometric morphism. -/
def sliceUnitAdjunction (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌) :
    mapHomotopyCategory (sliceGeometricMorphism p U).inverseImage ⊣
      mapHomotopyCategory (sliceGeometricMorphism p U).pushforward := by
  let : X.Quasicategory := p.leftExact.2.1
  let : Y.Quasicategory := p.leftExact.1
  let : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (sliceGeometricMorphism p U).adjunction.nonempty_adjunction.some

open SliceAdjunction in
/-- The native slice direct image is ambient direct image followed by pullback along the
ambient unit at `U`. The pullback is supplied by a family of actual limiting squares in `Y`,
via the comparison of the join slice with the target fiber of the arrow category. -/
theorem exists_slicePushforward_pullback_unit [Y.Quasicategory]
    (p : GeometricMorphism.{u, u + 1} X Y)
    (U : Y _⦋0⦌) (η : AdjunctionUnitTransformation p.inverseImage p.pushforward)
    (hη : η.IsUnit) :
    let c : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
    let G := eqToHom (congrArg simplicialOvercategory (SSet.const_comp U p.inverseImage).symm) ≫
      simplicialOvercategoryPostcomp (c ≫ p.inverseImage) p.pushforward
    ∃ (r : _) (_ : PullbackAlong (unitEdge η c) r)
      (B : simplicialOvercategory ((c ≫ p.inverseImage) ≫ p.pushforward) ⟶ sliceOver U),
      AreHomotopic (B ≫ toArrowSlice c)
        (toArrowSlice _ ≫ eqToHom (congrArg ArrowSlice (unitEdge_target η c).symm) ≫
          r ≫ eqToHom (congrArg ArrowSlice (unitEdge_source η c))) ∧
      IsQuasicategoryLeftAdjoint (sliceGeometricMorphism p U).inverseImage (G ≫ B) ∧
      AreHomotopic (sliceGeometricMorphism p U).pushforward (G ≫ B) := by
  let : X.Quasicategory := p.leftExact.2.1
  let c : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  have hY := (isCartesianFibration_arrowTarget_iff_cospanLimits (X := Y)).1
    p.targetTopos.connectivityAmbient.isCartesianFibration
  obtain ⟨r, hr, B, R, hB, hR, hRB⟩ := exists_sliceAdjunction_of_unit η hη hY c
  let i : simplicialOvercategory (c ≫ p.inverseImage) ≅
      sliceOver (p.inverseImage.app (op ⦋0⦌) U) :=
    eqToIso (congrArg simplicialOvercategory (SSet.const_comp U p.inverseImage))
  let : (simplicialOvercategory (c ≫ p.inverseImage)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have hComp {d : (Δ[0] : SSet.{u + 1}) ⟶ X} (hd : c ≫ p.inverseImage = d) :
      (simplicialOvercategoryPostcomp c p.inverseImage ≫
        eqToHom (congrArg simplicialOvercategory hd)) ≫ overcategoryArrow d =
        overcategoryArrow c ≫ (ihom (Δ[1] : SSet.{u + 1})).map p.inverseImage := by
    subst d
    simp only [eqToHom_refl, Category.comp_id]
    apply uncurry_injective
    rw [uncurry_overcategoryArrow, uncurry_natural_right]
    have h := uncurry_overcategoryArrow c (𝟙 (sliceOver U))
    rw [Category.id_comp] at h
    rw [h]
    have hPost := simplicialOvercategoryHomEquiv_postcomp c p.inverseImage (𝟙 (sliceOver U))
    rw [Category.id_comp] at hPost
    rw [hPost]
    simp only [Category.assoc, c, sliceOver]
  let d : (Δ[0] : SSet.{u + 1}) ⟶ X := SSet.const (p.inverseImage.app (op ⦋0⦌) U)
  let j := overcategoryToFixedTargetArrowFiber d
  let L := simplicialOvercategoryPostcomp c p.inverseImage ≫ i.hom
  have hL : AreHomotopic L (sliceGeometricMorphism p U).inverseImage := by
    let : (fixedTargetArrowFiber d).Quasicategory :=
      (isInfinityTopos_targetEvalFiber p.sourceTopos
        (p.inverseImage.app (op ⦋0⦌) U)).quasicategory_ambient
    obtain ⟨jInv, hInv, _⟩ := (categoricalEquivalences_iff_exists_inverse j).1
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber d)
    have hRetract := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hInv
    have hArrow : L ≫ j = (sliceGeometricMorphism p U).inverseImage ≫ j := by
      apply pullback.hom_ext
      · simp only [Category.assoc]
        change L ≫ overcategoryArrow d =
          (sliceGeometricMorphism p U).inverseImage ≫ overcategoryArrow d
        rw [sliceGeometricMorphism_inverseImage, sliceInverseImage, pointSliceMap_overcategoryArrow]
        exact hComp (SSet.const_comp U p.inverseImage)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hCancel {A : SSet.{u + 1}} (a : A ⟶ simplicialOvercategory d) :
        AreHomotopic ((a ≫ j) ≫ jInv) a := by
      have h := hRetract.comp_left a
      rw [Category.comp_id] at h
      rw [Category.assoc]
      exact h
    exact (hCancel L).symm.trans (hArrow.symm ▸ hCancel (sliceGeometricMorphism p U).inverseImage)
  have hi : IsQuasicategoryLeftAdjoint i.hom i.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (by rw [i.hom_inv_id]; exact .refl _)
      (by rw [i.inv_hom_id]; exact .refl _)
  have hR' : IsQuasicategoryLeftAdjoint (sliceGeometricMorphism p U).inverseImage (i.inv ≫ R) := by
    exact (isQuasicategoryLeftAdjoint_comp _ _ _ _ hR hi).of_areHomotopic_left hL
  have hRB' := hRB.comp_left i.inv
  rw [← Category.assoc] at hRB'
  exact ⟨r, hr, B, hB, hR'.of_areHomotopic_right hRB',
    ((sliceGeometricMorphism p U).adjunction.areHomotopic_rightAdjoint hR').trans hRB'⟩

/-- The comparison of the native slice endofunctor with a right-adjoint model intertwines
the two actual units. In particular the model in
`exists_slicePushforward_pullback_unit` computes `F ↦ U ×_{p_*p^*U} p_*p^*F`. -/
theorem exists_sliceUnit_comparison (p : GeometricMorphism.{u, u + 1} X Y) (U : Y _⦋0⦌)
    {R : sliceOver (p.inverseImage.app (op ⦋0⦌) U) ⟶ sliceOver U}
    (adj : mapHomotopyCategory (sliceGeometricMorphism p U).inverseImage ⊣ mapHomotopyCategory R) :
    let L := mapHomotopyCategory (sliceGeometricMorphism p U).inverseImage
    ∃ θ : L ⋙ mapHomotopyCategory (sliceGeometricMorphism p U).pushforward ≅
        L ⋙ mapHomotopyCategory R,
      (sliceUnitAdjunction p U).unit ≫ θ.hom = adj.unit := by
  exact ⟨Functor.isoWhiskerLeft _ ((sliceUnitAdjunction p U).rightAdjointUniq adj),
    Adjunction.unit_rightAdjointUniq_hom _ _⟩

end SliceUnit

section BaseChangeUnit

variable {X' X Y' Y : SSet.{u + 1}}
  {q' : GeometricMorphism.{u, u + 1} X' X} {p' : GeometricMorphism.{u, u + 1} X' Y'}
  {p : GeometricMorphism.{u, u + 1} X Y} {q : GeometricMorphism.{u, u + 1} Y' Y}

/-- Proper base change intertwines the actual units. The comparison is the push-pull mate
followed by the direct image of the comparison of the two composite inverse images. -/
theorem exists_unitIso_of_isToposFiberProduct
    (hp : IsProperGeometricMorphism p) (hpb : IsToposFiberProduct q' p' p q)
    (adjp : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    (adjp' : mapHomotopyCategory p'.inverseImage ⊣ mapHomotopyCategory p'.pushforward) :
    let Q := mapHomotopyCategory q.inverseImage
    let L := mapHomotopyCategory p.inverseImage
    let R := mapHomotopyCategory p.pushforward
    let L' := mapHomotopyCategory p'.inverseImage
    let R' := mapHomotopyCategory p'.pushforward
    ∃ β : (L ⋙ R) ⋙ Q ≅ Q ⋙ (L' ⋙ R'),
      ∀ F, Q.map (adjp.unit.app F) ≫ β.hom.app F = adjp'.unit.app (Q.obj F) := by
  let : X.Quasicategory := p.leftExact.2.1
  let : Y.Quasicategory := p.leftExact.1
  let : X'.Quasicategory := p'.leftExact.2.1
  let : Y'.Quasicategory := p'.leftExact.1
  obtain ⟨σ, hσ, hTop, hBot, hLeft, hRight⟩ := hpb
  obtain ⟨θ, hθ⟩ := ClosedSubtoposFiberProduct.exists_iso_of_sides q' p' p q
    hTop hBot hLeft hRight
  obtain ⟨adjq⟩ := q.adjunction.nonempty_adjunction
  obtain ⟨adjq'⟩ := q'.adjunction.nonempty_adjunction
  have : IsIso (pushPullTransform adjq adjq' θ.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adjq adjq' θ).1
      (hθ.1 (isLeftAdjointableToposSquare_of_isPullbackSquare hp hσ hRight))
  let κ := ((adjp.comp adjq').ofNatIsoRight θ).leftAdjointUniq (adjq.comp adjp')
  let β := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (asIso (pushPullTransform adjq adjq' θ.hom)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight κ _ ≪≫ Functor.associator _ _ _
  refine ⟨β, fun F ↦ ?_⟩
  simp only [β, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    asIso_hom, Category.id_comp, Category.comp_id]
  apply (adjq.homEquiv _ _).injective
  have hMate := adj_homEquiv_pushPullTransform adjq adjq' θ.hom
    ((mapHomotopyCategory p.inverseImage).obj F)
  have hUnit := Adjunction.unit_leftAdjointUniq_hom_app
    ((adjp.comp adjq').ofNatIsoRight θ) (adjq.comp adjp') F
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  refine (congrArg (fun t ↦ adjp.unit.app F ≫ t ≫
    (mapHomotopyCategory q.pushforward).map
      ((mapHomotopyCategory p'.pushforward).map (κ.hom.app F))) hMate).trans
    (Eq.trans ?_ (adjq.homEquiv_unit (X := F)
      (f := adjp'.unit.app ((mapHomotopyCategory q.inverseImage).obj F))).symm)
  simpa using hUnit

end BaseChangeUnit

/-- The composite of two reindexings carries the unit to the unit under the pasted comparison.
The two comparison isomorphisms may in particular be the mates for successive pullback squares. -/
theorem exists_unitIso_comp {A B C : Type*} [Category A] [Category B] [Category C]
    {TA : A ⥤ A} {TB : B ⥤ B} {TC : C ⥤ C}
    (ηA : 𝟭 A ⟶ TA) (ηB : 𝟭 B ⟶ TB) (ηC : 𝟭 C ⟶ TC)
    (Q : A ⥤ B) (S : B ⥤ C)
    (α : TA ⋙ Q ≅ Q ⋙ TB) (β : TB ⋙ S ≅ S ⋙ TC)
    (hα : ∀ F, Q.map (ηA.app F) ≫ α.hom.app F = ηB.app (Q.obj F))
    (hβ : ∀ F, S.map (ηB.app F) ≫ β.hom.app F = ηC.app (S.obj F)) :
    ∃ γ : TA ⋙ (Q ⋙ S) ≅ (Q ⋙ S) ⋙ TC, ∀ F,
      (Q ⋙ S).map (ηA.app F) ≫ γ.hom.app F = ηC.app ((Q ⋙ S).obj F) := by
  refine ⟨(Functor.associator TA Q S).symm ≪≫ Functor.isoWhiskerRight α S ≪≫
    Functor.associator Q TB S ≪≫ Functor.isoWhiskerLeft Q β ≪≫
    (Functor.associator Q S TC).symm, fun F ↦ ?_⟩
  simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, ← S.map_comp, hα, hβ]

section ColimitUnit

open IntervalCorrespondence (intervalFace intervalEdge)

variable {X Y : SSet.{u + 1}}

/-- Unit invertibility extends across a colimit cone carried to a colimit by the
pushforward-pullback endofunctor. The preservation premise refers to this actual cone. -/
theorem isIso_unit_of_preserved_colimit
    (p : GeometricMorphism.{u, u + 1} X Y)
    (adj : mapHomotopyCategory p.inverseImage ⊣ mapHomotopyCategory p.pushforward)
    {K : SSet.{u + 1}} (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    (hpres : IsColimitDiagram (c ≫ p.inverseImage ≫ p.pushforward))
    (hvert : ∀ k : K _⦋0⦌, IsIso (adj.unit.app
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)))) :
    IsIso (adj.unit.app
      (HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)))) := by
  let : X.Quasicategory := p.leftExact.2.1
  let : Y.Quasicategory := p.leftExact.1
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 p.adjunction
  obtain ⟨adjη, hAdjη⟩ := hη.hasPointwiseCounit.exists_adjunction
  have hIso (y : Y _⦋0⦌) : IsIso (homMk (η.component y)) ↔
      IsIso (adj.unit.app (HomotopyCategory.mk y)) := by
    rw [← hAdjη, ← Adjunction.unit_rightAdjointUniq_hom_app adjη adj]
    exact (isIso_comp_right_iff _ _).symm
  have hAt (y : Y _⦋0⦌) :
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (intervalEdge y ≫ η.h)))) ↔
        IsIso (homMk (η.component y)) := by
    have hEdge : (Edge.mk' (SSet.yonedaEquiv (intervalEdge y ≫ η.h))).edge =
        (η.component y).edge := by
      rw [Edge.mk'_edge]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, η.component_yoneda]
    exact ⟨isIso_homMk_of_edge_eq _ _ hEdge, isIso_homMk_of_edge_eq _ _ hEdge.symm⟩
  have h₀ : IsColimitDiagram (c ≫ intervalFace Y 0 ≫ η.h) := by
    change IsColimitDiagram (c ≫ SSet.ι₀ ≫ η.h)
    rw [η.h₀, Category.comp_id]
    exact hc
  have h₁ : IsColimitDiagram (c ≫ intervalFace Y 1 ≫ η.h) := by
    change IsColimitDiagram (c ≫ SSet.ι₁ ≫ η.h)
    rw [η.h₁]
    exact hpres
  have h := isIso_intervalComponent_at_colimitCone c η.h h₀ h₁
    (fun k ↦ (hAt _).2 ((hIso _).2 (hvert k)))
  have hApex : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) =
      c.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    rw [SSet.yonedaEquiv_comp]
    rfl
  rw [hApex] at h
  exact (hIso _).1 ((hAt _).1 h)

end ColimitUnit

section SliceDetection

variable {X Y : SSet.{u + 1}}

/-- An effective-epimorphic family of étale charts detects the unit on the native
slice morphism whenever its square over the ambient morphism is a topos fiber product. -/
theorem isIso_sliceUnit_of_etale_locally_constant
    (p : GeometricMorphism.{u, u + 1} X Y) (hp : IsProperGeometricMorphism p)
    (hshape : ∀ (V : Y _⦋0⦌) (q : GeometricMorphism.{u, u + 1} (sliceOver V) spaces.{u}),
      ToposShape.IsShapeEquivalence (sliceGeometricMorphism p V) q)
    (U : Y _⦋0⦌)
    {πX : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    {πY : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hpb : IsToposFiberProduct πX (sliceGeometricMorphism p U) p πY)
    (F : (sliceOver U).HomotopyCategory)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ sliceOver U) (hc : IsColimitDiagram c)
    {t : (sliceOver U) _⦋0⦌} (ht : IsFinal (sliceOver U) t)
    (e : (sliceOver U).Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (he : IsEffectiveEpimorphism e)
    (hcharts : ∀ k : K _⦋0⦌,
      let V := (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k
      ∃ (π : GeometricMorphism.{u, u + 1} (sliceOver V) (sliceOver U))
        (_ : IsQuasicategoryLeftAdjoint (sliceProj V) π.inverseImage)
        (q : GeometricMorphism.{u, u + 1} (sliceOver V) spaces.{u})
        (A : spaces.{u}.HomotopyCategory),
        Nonempty ((mapHomotopyCategory π.inverseImage).obj F ≅
          (mapHomotopyCategory q.inverseImage).obj A)) :
    IsIso ((sliceUnitAdjunction p U).unit.app F) := by
  let : X.Quasicategory := p.leftExact.2.1
  let : Y.Quasicategory := p.leftExact.1
  let : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let : (sliceOver (p.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hpU : IsProperGeometricMorphism (sliceGeometricMorphism p U) := by
    obtain ⟨σ, hσ, _, _, hLeft, hRight⟩ := hpb
    exact isProperGeometricMorphism_of_isPullbackSquare σ hσ hLeft hRight hp
  exact CellLikeArbitraryBaseConverse.isIso_unit_of_etale_locally_constant hpU
    (forall_isShapeEquivalence_slice_of_isToposFiberProduct hp hshape hpb)
    (sliceUnitAdjunction p U) F c hc ht e he hcharts

/-- The unit comparison on the two native slices, given the two topos fiber products
for the ambient chart and for its reindexing. -/
theorem exists_sliceUnitIso_of_isToposFiberProduct
    (p : GeometricMorphism.{u, u + 1} X Y) (hp : IsProperGeometricMorphism p)
    {U V : Y _⦋0⦌} (f : Y.Edge V U)
    {πX : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    {πY : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hU : IsToposFiberProduct πX (sliceGeometricMorphism p U) p πY)
    (hf : IsToposFiberProduct
      (slicePullbackMorphism p.sourceTopos (f.map p.inverseImage)).toGeometricMorphism
      (sliceGeometricMorphism p V) (sliceGeometricMorphism p U)
      (slicePullbackMorphism p.targetTopos f).toGeometricMorphism) :
    let Q := mapHomotopyCategory (slicePullbackMorphism p.targetTopos f).inverseImage
    let TU := mapHomotopyCategory (sliceGeometricMorphism p U).inverseImage ⋙
      mapHomotopyCategory (sliceGeometricMorphism p U).pushforward
    let TV := mapHomotopyCategory (sliceGeometricMorphism p V).inverseImage ⋙
      mapHomotopyCategory (sliceGeometricMorphism p V).pushforward
    ∃ β : TU ⋙ Q ≅ Q ⋙ TV, ∀ F,
      Q.map ((sliceUnitAdjunction p U).unit.app F) ≫ β.hom.app F =
        (sliceUnitAdjunction p V).unit.app (Q.obj F) := by
  obtain ⟨σ, hσ, _, _, hLeft, hRight⟩ := hU
  exact exists_unitIso_of_isToposFiberProduct
    (isProperGeometricMorphism_of_isPullbackSquare σ hσ hLeft hRight hp)
    hf (sliceUnitAdjunction p U) (sliceUnitAdjunction p V)

end SliceDetection

end

end HigherToposTheory.CellLikeSelfIndexingUnit
