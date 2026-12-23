module

public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# Inverse images of homotopy groups

Let `F` be the inverse image functor of a geometric morphism of ∞-topoi. We prove
[HTT Remark 6.5.1.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678):
the functor `F` carries the homotopy groups of a morphism `g`, with their base points, to those of
`F g` (`IsInfinityTopos.isRelativeSphereHomotopyGroup_map`).

The functor `F` preserves the cotensors with spheres, which are finite limits. It also preserves
`0`-truncations in slices, since it preserves `1`-connective and `0`-truncated morphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The functor of slices given by `F` preserves the identities. -/
theorem pointSliceMap_id {C D : SSet.{u}} (F : C ⟶ D) (x : C _⦋0⦌) :
    (pointSliceMap F x).app (op ⦋0⦌) (overcategoryVertex (Edge.id x)) =
      overcategoryVertex (Edge.id (F.app (op ⦋0⦌) x)) := by
  rw [pointSliceMap_overcategoryVertex, Edge.map_id]

namespace IsInfinityTopos

variable {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
  (hX : IsInfinityTopos.{u, u + 1} X) (hY : IsInfinityTopos.{u, u + 1} Y) {F : Y ⟶ X} {G : X ⟶ Y}
  (hAdj : IsQuasicategoryLeftAdjoint F G) (hF : IsLeftExact F)

include hX hY hAdj hF

/-- The inverse image functor of a geometric morphism preserves pointed `0`-truncations in
slices. -/
theorem isPointedZeroTruncation_map_pointSliceMap {x : Y _⦋0⦌}
    {o s t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    {σ : Edge o s} {b : Edge o t} (hb : IsPointedZeroTruncation σ b) :
    IsPointedZeroTruncation (σ.map (pointSliceMap F x)) (b.map (pointSliceMap F x)) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨τ, hτ, h⟩ := hb
  have hc : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
      (τ.map (simplicialOvercategoryProjection _)) :=
    hY.isNConnective_map_of_isLocalizationMorphism_zero τ hτ
  rw [connectivityDegreeOfInt_natCast] at hc
  have hc' := hY.connectivityAmbient.isNConnective_map_of_isLeftExact hX.connectivityAmbient hF
    (fun _ _ _ he ↦ hAdj.isEffectiveEpimorphism_map hF he) 1 hc
  have hedge : ((τ.map (pointSliceMap F x)).map (simplicialOvercategoryProjection _)).edge =
      ((τ.map (simplicialOvercategoryProjection _)).map F).edge :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection F x) (op ⦋1⦌)) τ.edge
  have ht : IsTruncatedObject 0 ((pointSliceMap F x).app (op ⦋0⦌) t) := by
    have ht := ((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).1
    rw [← overcategoryVertex_overVertexEdgeStruct x t,
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at ht
    rw [← overcategoryVertex_overVertexEdgeStruct x t, pointSliceMap_overcategoryVertex,
      ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
    refine hF.isTruncatedMorphism_map (fun K hK p ↦ ?_) 0 _ ht
    have := hK
    obtain ⟨q, rfl, hq⟩ := hY.connectivityAmbient.exists_isLimitDiagram K p
    exact ⟨(simplicialOvercategoryVertexEquiv _).symm ⟨q, rfl⟩,
      (isInfinityLimit_iff_isLimitDiagram _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  refine ⟨τ.map (pointSliceMap F x), hX.connectivityAmbient.isLocalizationMorphism_overcategory _
    (n := 0) ?_ ht, ?_⟩
  · change IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ)) _
    rw [connectivityDegreeOfInt_natCast]
    exact (isNConnective_iff_of_edge_eq hedge _).2 hc'
  · exact ((mapHomotopyCategory (pointSliceMap F x)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (pointSliceMap F x)).map h)

/-- **HTT Remark 6.5.1.4.** Let `F : Y ⟶ X` be the inverse image functor of a geometric morphism of
∞-topoi, and let `g : x ⟶ y` be a morphism of `Y`. If `(t, b)` is the homotopy group of `g` in
degree `n`, then its image under the functor of slices `Y_{/x} ⟶ X_{/F x}` is the homotopy group of
`F g` in degree `n`. -/
theorem isRelativeSphereHomotopyGroup_map {x y : Y _⦋0⦌} {g : Edge x y} {n : ℕ}
    {k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup g n k b) :
    IsRelativeSphereHomotopyGroup (g.map F) n k
      ((b.map (pointSliceMap F x)).ofEq (pointSliceMap_id F x) rfl) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let Ψ := pointSliceMap F y
  let πY := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)
  let πX := simplicialOvercategoryProjection
    (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hΨ : Ψ ≫ πX = πY ≫ F := pointSliceMap_projection F y
  have key {v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
      {w : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌} (hvw : Ψ.app (op ⦋0⦌) v = w)
      (hv : πY.app (op ⦋0⦌) v = x) (hw : πX.app (op ⦋0⦌) w = F.app (op ⦋0⦌) x)
      (hb : IsRelativeCotensorComponents πY hv k b) : IsRelativeCotensorComponents πX hw k
        ((b.map (pointSliceMap F x)).ofEq (pointSliceMap_id F x) rfl) := by
    subst hvw
    subst hv
    obtain ⟨q, hq, hlim⟩ := hY.connectivityAmbient.exists_isLimitDiagram_overcategory y
      (∂Δ[n + 1] : SSet.{u + 1}) (SSet.const v)
    obtain ⟨κ, h⟩ := hlim.exists_isConstantConeMorphism hq
    have hlim' : IsLimitDiagram (q ≫ Ψ) := isLimitDiagram_comp_pointSliceMap F y hlim
      fun r hr ↦ hF.isLimitDiagram_postcomp
        (@finite_rightCone (∂Δ[n + 1] : SSet.{u + 1}) inferInstance) hr
    have hc : IsConstantConeMorphism (F.app (op ⦋0⦌) (πY.app (op ⦋0⦌) v)) ((q ≫ Ψ) ≫ πX)
        ((κ ≫ Ψ) ≫ πX) := by
      rw [Category.assoc, Category.assoc, hΨ, ← Category.assoc, ← Category.assoc]
      exact (h.comp πY).comp F
    refine (isRelativeCotensorComponents_iff (isRightFibration_simplicialOvercategoryProjection _)
      hw k _ (h.comp Ψ) hlim' hc).2 ?_
    have hb' := (isRelativeCotensorComponents_iff
      (isRightFibration_simplicialOvercategoryProjection _) rfl k b h hlim (h.comp πY)).1 hb
    refine (hX.isPointedZeroTruncation_map_pointSliceMap hY hAdj hF hb').of_edge_eq ?_ rfl
    refine ((h.comp πY).comp_constantPoint_edge F k).symm.trans
      (IsConstantConeMorphism.constantPoint_edge_eq _ _ _ _ ?_)
    rw [Category.assoc, Category.assoc, hΨ]
  exact key (pointSliceMap_overcategoryVertex F g) _ _ hb

end IsInfinityTopos

end

end HigherToposTheory
