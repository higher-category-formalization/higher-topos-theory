module

import all HigherToposTheory.Chapter6.OriginalHemisphere.OriginalBoundarySourceUnitMate
import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderBoundaryMate
import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderStrictSliceEdges
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictBoundaryLastVertex

open CategoryTheory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

open KanSliceBaseChange SplitUniverseQuillen

local notation "⟪" e "⟫" => HomotopyCategory.homMk e
local notation "pt" => coherentNerveVertexEquiv

set_option backward.isDefEq.respectTransparency false in
/-- With the unreflected strict object and its comparison fixed, represent
the supplied arrow by a strict map having that domain. The arrow isomorphism
uses the specified domain comparison. -/
theorem exists_strictSliceMap_presentingEdge_at {S : SSet.{u}} {D : SSet.{u+1}}
    [D.Quasicategory] (J : nerve S ⟶ D) (hJ : categoricalEquivalences J)
    (A : KanSlice S) {a b : D _⦋0⦌} (e : Edge a b)
    (s : HomotopyCategory.mk (J.app _ ((pt (lifted.{u,u+1} (KanSlice S))).symm A)) ≅
      HomotopyCategory.mk a) :
    ∃ (B : KanSlice S) (m : A.val ⟶ B.val)
      (j : Arrow.mk ⟪(strictSliceEdge m).map J⟫ ≅ Arrow.mk ⟪e⟫), j.hom.left = s.hom := by
  let G := mapHomotopyCategory J
  let : G.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hJ
  let C := lifted.{u,u+1} (KanSlice S)
  obtain ⟨c, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage (F := G) (HomotopyCategory.mk b)
  let B : KanSlice S := pt C (HomotopyCategory.objEquiv c)
  have hB : HomotopyCategory.mk ((pt C).symm B) = c := by
    change HomotopyCategory.mk ((pt C).symm (pt C (HomotopyCategory.objEquiv c))) = _
    rw [Equiv.symm_apply_apply]
    exact (HomotopyCategory.objEquiv).symm_apply_apply c
  let t' := G.mapIso (eqToIso hB) ≪≫ t
  let k : G.obj (HomotopyCategory.mk ((pt C).symm A)) ⟶
      G.obj (HomotopyCategory.mk ((pt C).symm B)) := s.hom ≫ ⟪e⟫ ≫ t'.inv
  let l := G.preimage k
  obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom l
  obtain ⟨m, hm⟩ := strictSliceEdge_surjective d
  have he : ⟪(strictSliceEdge m).map J⟫ = k := by
    rw [hm, ← mapHomotopyCategory_map_homMk, hd, Functor.map_preimage]
  refine ⟨B, m, Arrow.isoMk' _ _ s t' ?_, rfl⟩
  change s.hom ≫ ⟪e⟫ = ⟪(strictSliceEdge m).map J⟫ ≫ t'.hom
  rw [he]
  change s.hom ≫ ⟪e⟫ = (s.hom ≫ ⟪e⟫ ≫ t'.inv) ≫ t'.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false in
/-- A strict representative of the given sphere unit in the common middle
chart pulls back to the supplied original source unit. This applies to a
prescribed strict domain as soon as its comparison to the evaluated sphere
is in hand. -/
theorem strictPullback_presentingSourceUnit_of_chart
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F) {X Y : SSet.{u}} (p : X ⟶ Y)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hc : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    {U V : KanSlice Y} (m : U.val ⟶ V.val)
    (hm : Arrow.mk ⟪(strictSliceEdge m).map CY⟫ ≅
      Arrow.mk ⟪τ.unit.map (sphereSliceProjection g)⟫) :
    Nonempty (Arrow.mk ⟪(strictSliceEdge (A := (kanPullback p).obj U)
      (B := (kanPullback p).obj V) ((Over.pullback p).map m)).map CX⟫ ≅
      Arrow.mk ⟪B.sourceUnit⟫) := by
  let k := strictSliceEdge (A := (kanPullback p).obj U) (B := (kanPullback p).obj V)
    ((Over.pullback p).map m)
  let m' := strictSliceEdge m
  let e := τ.unit.map (sphereSliceProjection g)
  obtain ⟨mate⟩ := arrow_iso_of_areHomotopic hc m'
  have hk : Arrow.mk ⟪m'.map (nervePullback p ≫ CX)⟫ = Arrow.mk ⟪k.map CX⟫ := by
    apply LeanFormalizations.Quasicategories.ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
    simp only [Edge.map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (CX.app _) (strictSliceEdge_pullback p m)
  let : IsIso ⟪B.comparison⟫ := B.comparison_isIso
  have hB : Arrow.mk ⟪B.sourceUnit⟫ ≅ Arrow.mk ⟪originalSphereUnit τ F⟫ :=
    Arrow.isoMk' _ _ (asIso ⟪B.comparison⟫) (Iso.refl _) (by
      simpa only [asIso_hom, Iso.refl_hom, Category.comp_id] using
        HomotopyCategory.homMk_comp_homMk B.sourceUnitTriangle)
  exact ⟨(eqToIso hk).symm ≪≫ mate ≪≫ (eqToIso (boundaryArrow_map_comp m' CY F)).symm ≪≫
    mapBoundaryArrowIso F hm ≪≫ hB.symm⟩


set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the two last-vertex domain comparisons are supplied, both
original units have strict representatives with precisely those domains.
The upper representative is pulled back along the common first fibration
and still presents the literal source unit of the original product. -/
theorem exists_commonBoundaryUnits
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hX : categoricalEquivalences CX) (hY : categoricalEquivalences CY)
    (hc : AreHomotopic (nervePullback p ≫ CX) (CY ≫ F))
    (s : HomotopyCategory.mk (CY.app _ ((pt (lifted.{u,u+1} (KanSlice Y))).symm
        (strictEvaluatedSphere q i))) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation)))
    (t : HomotopyCategory.mk (CX.app _ ((pt (lifted.{u,u+1} (KanSlice X))).symm
        (strictEvaluatedEquator p i))) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app _ (overcategoryVertex υ.evaluation))) :
    ∃ (V : KanSlice Y) (W : KanSlice X)
      (m : (strictEvaluatedSphere q i).val ⟶ V.val) (n : (strictEvaluatedEquator p i).val ⟶ W.val)
      (e : Arrow.mk ⟪(strictSliceEdge m).map CY⟫ ≅
        Arrow.mk ⟪τ.unit.map (sphereSliceProjection g)⟫)
      (d : Arrow.mk ⟪(strictSliceEdge n).map CX⟫ ≅
        Arrow.mk ⟪υ.unit.map (triangleBoundaryProjection σ)⟫),
      e.hom.left = s.hom ∧ d.hom.left = t.hom ∧
      Nonempty (Arrow.mk ⟪(strictSliceEdge
        (A := (kanPullback p).obj (strictEvaluatedSphere q i))
        (B := (kanPullback p).obj V) ((Over.pullback p).map m)).map CX⟫ ≅
        Arrow.mk ⟪B.sourceUnit⟫) := by
  obtain ⟨V, m, e, he⟩ := exists_strictSliceMap_presentingEdge_at CY hY (strictEvaluatedSphere q i)
    (τ.unit.map (sphereSliceProjection g)) s
  obtain ⟨W, n, d, hd⟩ := exists_strictSliceMap_presentingEdge_at CX hX (strictEvaluatedEquator p i)
    (υ.unit.map (triangleBoundaryProjection σ)) t
  exact ⟨V, W, m, n, e, d, he, hd, strictPullback_presentingSourceUnit_of_chart B p CX CY hc m e⟩

end
end HigherToposTheory.RelativeHomotopyBoundary
