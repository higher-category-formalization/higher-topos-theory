module

public import HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
public import HigherToposTheory.Chapter5.SiftedColimitProducts
import all HigherToposTheory.Chapter7.InternalLeftFibrationInclusion
import HigherToposTheory.Chapter6.EssentialImageClosure
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter6.SliceEssentialImageReduction
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import HigherToposTheory.Chapter7.ProductLeftExactInverse

/-!
# Lifting the diagonal on internal left fibrations

The source of a point-slice object detects membership in the essential image of a fully faithful
coefficient map. For internal left fibrations, membership then follows from the underlying
values at each vertex of the simplicial object. Thus a coherent realization of the external
diagonal descends through the coefficient inclusion when its actual degree values are products
of the two specified local values.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u w

namespace HigherToposTheory

noncomputable section

/-- A point-slice object belongs to the image of a fully faithful functor as soon as its source
does. The lifted arrow has the original given target in the source quasicategory. -/
theorem SimplicialMap.IsFullyFaithful.mem_essImage_pointSliceMap_of_mem_essImage_source
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D}
    (hF : SimplicialMap.IsFullyFaithful F) (I : C _⦋0⦌)
    (a : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) I) :
      (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (ha : (mapHomotopyCategory F).essImage (HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const (F.app (op ⦋0⦌) I))).app (op ⦋0⦌) a))) :
    (mapHomotopyCategory (pointSliceMap F I)).essImage (HomotopyCategory.mk a) := by
  let p : (Δ[0] : SSet.{u}) ⟶ D := SSet.const (F.app (op ⦋0⦌) I)
  let π := simplicialOvercategoryProjection p
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let g := overVertexEdgeStruct (F.app (op ⦋0⦌) I) a
  obtain ⟨bObj, ⟨iso⟩⟩ := ha
  induction bObj using HomotopyCategory.rec with
  | mk b =>
    obtain ⟨hFOrd⟩ := hF.ordinary
    let : (mapHomotopyCategory F).Full := hFOrd.full
    let hMap : (mapHomotopyCategory F).obj (HomotopyCategory.mk b) ⟶
        (mapHomotopyCategory F).obj (HomotopyCategory.mk I) := iso.hom ≫ homMk g
    obtain ⟨eHom, heHom⟩ := (mapHomotopyCategory F).map_surjective hMap
    obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom eHom
    change Edge b I at e
    change homMk e = eHom at he
    have hComp : iso.hom ≫ homMk g = homMk (e.map F) := by
      rw [← mapHomotopyCategory_map_homMk, he]
      exact heHom.symm
    let b' := overcategoryVertex (e.map F)
    let Q := overHomotopyFunctor (F.app (op ⦋0⦌) I)
    let j : Q.obj (HomotopyCategory.mk b') ≅ Over.mk (homMk (e.map F)) := overIso (e.map F)
    let k' : Q.obj (HomotopyCategory.mk b') ⟶ Q.obj (HomotopyCategory.mk a) :=
      j.hom ≫ Over.homMk iso.hom hComp
    obtain ⟨k, hk⟩ := Q.map_surjective k'
    obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom k
    change Edge b' a at t
    change homMk t = k at ht
    have hMapT : Q.map (homMk t) = k' := (congrArg Q.map ht).trans hk
    have hIsoT : IsIso (homMk (t.map π)) := by
      have htLeft := congrArg (fun m ↦ m.left) hMapT
      rw [overHomotopyFunctor_map_homMk] at htLeft
      let J := Over.forget (HomotopyCategory.mk (F.app (op ⦋0⦌) I))
      change homMk (t.map π) = J.map j.hom ≫ iso.hom at htLeft
      rw [htLeft]
      have : IsIso (J.map j.hom) := (J.mapIso j).isIso_hom
      exact IsIso.comp_isIso' this iso.isIso_hom
    have hIso : IsIso (homMk t) := isIso_homMk_of_isRightFibration π
      (isRightFibration_simplicialOvercategoryProjection _) t hIsoT
    refine ⟨HomotopyCategory.mk (overcategoryVertex e), ⟨?_⟩⟩
    change HomotopyCategory.mk ((pointSliceMap F I).app (op ⦋0⦌) (overcategoryVertex e)) ≅
      HomotopyCategory.mk a
    rw [pointSliceMap_overcategoryVertex]
    exact asIso (homMk t)

namespace InternalLeftFibration

variable {K C D : SSet.{u}}

/-- Membership of a vertex in the full diagram subcategory is the literal family of
pullback comparisons for that slice object. -/
theorem mem_diagrams_obj_zero {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (a : (DiagramSlice I) _⦋0⦌) :
    a ∈ (diagrams edges I).obj (op ⦋0⦌) ↔ HasPullbackComparisons edges I a :=
  mem_fullSubcategory_obj_zero _ _

/-- The identity of the base diagram is an object of the internal left-fibration subcategory. -/
theorem hasPullbackComparisons_identity [C.Quasicategory]
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K)) (I : ((ihom K).obj C) _⦋0⦌) :
    HasPullbackComparisons edges I (overcategoryVertex (Edge.id I)) :=
  fun n ↦ isPullbackSquare_comparisonSquare_identity I (edges n)

variable [C.Quasicategory] [D.Quasicategory]

private theorem mem_essImage_functionSpaceVertex_of_pointwise {R : C ⟶ D}
    (hR : SimplicialMap.IsFullyFaithful R) (F : ((ihom K).obj D) _⦋0⦌)
    (h : ∀ k : K _⦋0⦌, (mapHomotopyCategory R).essImage (HomotopyCategory.mk
      ((evalAtVertex k D).app (op ⦋0⦌) F))) :
    (mapHomotopyCategory ((ihom K).map R)).essImage (HomotopyCategory.mk F) := by
  let d := (functionSpaceVertexEquiv K D).symm F
  obtain ⟨a, ha⟩ := hR.exists_lift_of_mem_essImage d (fun k ↦ by
    have hk := evalAtVertex_app_functionSpaceVertexEquiv d k
    rw [Equiv.apply_symm_apply] at hk
    exact hk ▸ h k)
  refine ⟨HomotopyCategory.mk (functionSpaceVertexEquiv K C a), ⟨?_⟩⟩
  change HomotopyCategory.mk (((ihom K).map R).app (op ⦋0⦌) (functionSpaceVertexEquiv K C a)) ≅
    HomotopyCategory.mk F
  rw [functionSpaceVertexEquiv_post]
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at ha
  have hF : functionSpaceVertexEquiv K D d = F := Equiv.apply_symm_apply _ _
  rw [hF] at ha
  exact ha.some

/-- If every value of the underlying presheaf diagram comes from the source coefficient category,
then its actual internal left fibration belongs to the essential image of the coefficient map. -/
theorem mem_essImage_map_of_pointwise {R : C ⟶ D} (hR : IsLeftExact R)
    (hff : SimplicialMap.IsFullyFaithful R) {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (a : (diagrams edges (imageDiagram R I) : SSet.{u}) _⦋0⦌)
    (ha : ∀ k : K _⦋0⦌, (mapHomotopyCategory R).essImage (HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D).app
        (op ⦋0⦌) a.val))) :
    (mapHomotopyCategory (map hR edges I)).essImage (HomotopyCategory.mk a) := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : (DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  let : (DiagramSlice (imageDiagram R I)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (diagrams edges (imageDiagram R I) : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let R' := pointSliceMap ((ihom K).map R) I
  have he := (FilteredDiagonalBaseChange.isFullyFaithful_ihom_map hff).mem_essImage_pointSliceMap_of_mem_essImage_source
    I a.val (mem_essImage_functionSpaceVertex_of_pointwise hff _ ha)
  obtain ⟨b, hb⟩ := he
  induction b using HomotopyCategory.rec with
  | mk b =>
    obtain ⟨j⟩ := hb
    change HomotopyCategory.mk (R'.app (op ⦋0⦌) b) ≅ HomotopyCategory.mk a.val at j
    have ha' : HasPullbackComparisons edges (imageDiagram R I) a.val :=
      (mem_fullSubcategory_obj_zero _ _).1 a.property
    have hb' : HasPullbackComparisons edges (imageDiagram R I) (R'.app (op ⦋0⦌) b) := fun n ↦
      comparisonSquare_isPullbackSquare_of_iso (imageDiagram R I) (edges n) j.symm (ha' n)
    have hb : HasPullbackComparisons edges I b :=
      (hasPullbackComparisons_pointSliceMap_iff hR hff edges I b).1 hb'
    let b₀ : (diagrams edges I : SSet.{u}) _⦋0⦌ :=
      ⟨b, (mem_fullSubcategory_obj_zero _ _).2 hb⟩
    refine ⟨HomotopyCategory.mk b₀, ⟨?_⟩⟩
    let m := (diagrams edges (imageDiagram R I)).ι
    have hm := (isFullyFaithful_fullSubcategory_ι
      (fun a ↦ HasPullbackComparisons edges (imageDiagram R I) (HomotopyCategory.objEquiv a))).ordinary
    apply hm.some.preimageIso
    have hj := congrArg (fun g ↦ g.app (op ⦋0⦌) b₀) (map_ι hR edges I)
    change (mapHomotopyCategory m).obj (HomotopyCategory.mk
      ((map hR edges I).app (op ⦋0⦌) b₀)) ≅ (mapHomotopyCategory m).obj (HomotopyCategory.mk a)
    change HomotopyCategory.mk ((map hR edges I ≫ m).app (op ⦋0⦌) b₀) ≅
      HomotopyCategory.mk a.val
    rw [hj]
    exact j

/-- A family of presheaf-side internal left fibrations whose underlying diagram values lie in
the localization image lifts as one coherent family. -/
theorem exists_lift_of_pointwise {T : SSet.{u}} {R : C ⟶ D} (hR : IsLeftExact R)
    (hff : SimplicialMap.IsFullyFaithful R) {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (d : T ⟶ (diagrams edges (imageDiagram R I) : SSet.{u}))
    (hd : ∀ (t : T _⦋0⦌) (k : K _⦋0⦌),
      (mapHomotopyCategory R).essImage (HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D).app
          (op ⦋0⦌) (d.app (op ⦋0⦌) t).val))) :
    ∃ d' : T ⟶ (diagrams edges I : SSet.{u}), AreHomotopic (d' ≫ map hR edges I) d := by
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  let : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  let : (DiagramSlice I).Quasicategory := quasicategory_simplicialOvercategory _
  let : (DiagramSlice (imageDiagram R I)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (diagrams edges I : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (diagrams edges (imageDiagram R I) : SSet.{u}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isFullyFaithful_map hR hff edges I).exists_lift_of_mem_essImage d fun t ↦
    mem_essImage_map_of_pointwise hR hff edges I (d.app (op ⦋0⦌) t) (hd t)

/-- A coherent presheaf-side realization of the external diagonal descends to the internal
left-fibration category when its degree values lie in the localization image. -/
theorem exists_diagonal_of_pointwise {T W : SSet.{u}} {R : C ⟶ D} (hR : IsLeftExact R)
    (hff : SimplicialMap.IsFullyFaithful R) {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (d : T ⟶ (diagrams edges (imageDiagram R I) : SSet.{u}))
    (realize : (diagrams edges (imageDiagram R I) : SSet.{u}) ⟶ W) (δ : T ⟶ W)
    (hdδ : AreHomotopic (d ≫ realize) δ)
    (hd : ∀ (t : T _⦋0⦌) (k : K _⦋0⦌),
      (mapHomotopyCategory R).essImage (HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D).app
          (op ⦋0⦌) (d.app (op ⦋0⦌) t).val))) :
    ∃ δY : T ⟶ (diagrams edges I : SSet.{u}),
      AreHomotopic (δY ≫ (map hR edges I ≫ realize)) δ := by
  obtain ⟨δY, hδY⟩ := exists_lift_of_pointwise hR hff edges I d hd
  have h := hδY.comp_right realize
  rw [Category.assoc] at h
  exact ⟨δY, h.trans hdδ⟩

/-- A presheaf-side diagonal whose actual values are the products of the two specified
local values descends over the whole parameter, with the same external diagonal comparison. -/
theorem exists_diagonal_of_pointwise_products {T W : SSet.{u}} {R : C ⟶ D}
    (hC : AdmitsFiniteColimits C.op) (hR : IsLeftExact R) (hff : SimplicialMap.IsFullyFaithful R)
    {ι : Type w} (edges : ι → ((Δ[1] : SSet.{u}) ⟶ K))
    (I : ((ihom K).obj C) _⦋0⦌) (x : T ⟶ C)
    (d : T ⟶ (diagrams edges (imageDiagram R I) : SSet.{u}))
    (realize : (diagrams edges (imageDiagram R I) : SSet.{u}) ⟶ W) (δ : T ⟶ W)
    (hdδ : AreHomotopic (d ≫ realize) δ)
    (hd : ∀ (t : T _⦋0⦌) (k : K _⦋0⦌),
      ∃ q : simplicialLeftCone binaryProductShape.{u} ⟶ D,
        IsLimitDiagram q ∧
        q.app (op ⦋0⦌) (simplicialLeftConeVertex binaryProductShape) =
          (simplicialOvercategoryProjection (SSet.const (imageDiagram R I)) ≫ evalAtVertex k D).app
            (op ⦋0⦌) (d.app (op ⦋0⦌) t).val ∧
        q.app (op ⦋0⦌) (binaryProductFoot false) = (x ≫ R).app (op ⦋0⦌) t ∧
        q.app (op ⦋0⦌) (binaryProductFoot true) =
          (evalAtVertex k C ≫ R).app (op ⦋0⦌) I) :
    ∃ δY : T ⟶ (diagrams edges I : SSet.{u}),
      AreHomotopic (δY ≫ (map hR edges I ≫ realize)) δ := by
  apply exists_diagonal_of_pointwise hR hff edges I d realize δ hdδ
  intro t k
  obtain ⟨q, hq, hapex, h₀, h₁⟩ := hd t k
  rw [← hapex]
  apply isStableUnderFiniteLimits_essentialImageProperty hC hR hff q hq
  intro v
  obtain ⟨i, hi⟩ := exists_leftConeBaseVertex_eq_binaryProductFoot v
  change (mapHomotopyCategory R).essImage (HomotopyCategory.mk
    (q.app (op ⦋0⦌) ((simplicialJoinInr (Δ[0] : SSet.{u}) binaryProductShape).app (op ⦋0⦌) v)))
  rw [hi]
  cases i
  · rw [h₀]
    exact ⟨HomotopyCategory.mk (x.app (op ⦋0⦌) t), ⟨Iso.refl _⟩⟩
  · rw [h₁]
    exact ⟨HomotopyCategory.mk ((evalAtVertex k C).app (op ⦋0⦌) I), ⟨Iso.refl _⟩⟩

end InternalLeftFibration
end
end HigherToposTheory
