module

import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderBoundaryMate
import all HigherToposTheory.Chapter6.OriginalHemisphere.ProviderStrictSliceEdges
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalReindexingContract
import all HigherToposTheory.Chapter6.KanSliceNerveAdjoints
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter2.HomotopicMorphisms
import all LeanFormalizations.Quasicategories.ArrowHomotopyComparison

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

private def mapBoundaryArrowIso {D E : SSet.{u}} (F : D ⟶ E)
    {a b c d : D _⦋0⦌} {e : Edge a b} {e' : Edge c d}
    (h : Arrow.mk (HomotopyCategory.homMk e) ≅ Arrow.mk (HomotopyCategory.homMk e')) :
    Arrow.mk (HomotopyCategory.homMk (e.map F)) ≅
      Arrow.mk (HomotopyCategory.homMk (e'.map F)) := by
  let G := mapHomotopyCategory F
  have h₁ (a b : D _⦋0⦌) (e : Edge a b) :
      G.mapArrow.obj (Arrow.mk (HomotopyCategory.homMk e)) =
        Arrow.mk (HomotopyCategory.homMk (e.map F)) := by
    change Arrow.mk (G.map (HomotopyCategory.homMk e)) = _
    rw [mapHomotopyCategory_map_homMk]
    rfl
  simpa only [h₁] using G.mapArrow.mapIso h

private theorem boundaryArrow_map_comp {D E F : SSet.{u}} {a b : D _⦋0⦌}
    (e : Edge a b) (H : D ⟶ E) (G : E ⟶ F) :
    Arrow.mk (HomotopyCategory.homMk ((e.map H).map G)) =
      Arrow.mk (HomotopyCategory.homMk (e.map (H ≫ G))) := by
  apply arrow_mk_homMk_eq_of_edge_eq
  simp only [Edge.map_edge, NatTrans.comp_app, ConcreteCategory.comp_apply]

open KanSliceBaseChange SplitUniverseQuillen SimplicialSliceAdjoints

set_option backward.isDefEq.respectTransparency false in
private theorem strictOverPoint_surjective {S : SSet.{u}} {A B : KanSlice S} :
    Function.Surjective (strictOverPoint (A := A) (B := B)) := by
  intro v
  let x := SSet.unitHomEquiv _ v
  let i : A.val.left ⟶ A.val.left ⊗ (Δ[0] : SSet.{u}) :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hi : i ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  let m : A.val ⟶ B.val := Over.homMk (i ≫ x.val) (by
    rw [Category.assoc, x.property, ← Category.assoc, hi, Category.id_comp])
  refine ⟨m, (SSet.unitHomEquiv _).injective ?_⟩
  simp only [strictOverPoint, Equiv.apply_symm_apply]
  apply Subtype.ext
  change fst _ _ ≫ i ≫ x.val = x.val
  have h : fst _ _ ≫ i = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hi, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, h, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem strictSliceEdge_surjective {S : SSet.{u}} {A B : KanSlice S}
    (e : Edge ((coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice S))).symm A)
      ((coherentNerveVertexEquiv (lifted.{u,u+1} (KanSlice S))).symm B)) :
    ∃ m : A.val ⟶ B.val, strictSliceEdge m = e := by
  let C := lifted.{u,u+1} (KanSlice S)
  let k : CoherentNerveEdge (C := C) A B := ⟨SSet.yonedaEquiv.symm e.edge, by
    constructor
    · change coherentNerveVertexEquiv C (SSet.yonedaEquiv
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) = A
      rw [e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · change coherentNerveVertexEquiv C (SSet.yonedaEquiv
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge)) = B
      rw [e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
  let E : (𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] B)) ≃ CoherentNerveEdge (C := C) A B :=
    (liftPointEquiv.{u,u+1} _).trans
      ((SSet.unitHomEquiv _).trans (coherentNerveEdgeEquiv (C := C) A B).symm)
  obtain ⟨m, hm⟩ := strictOverPoint_surjective (E.symm k)
  refine ⟨m, Edge.ext ?_⟩
  have he : strictSliceNerveEdge m = k := by
    change E (strictOverPoint m) = k
    rw [hm, Equiv.apply_symm_apply]
  rw [strictSliceEdge_edge, he]
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary arrow class in the original target slice has a strict
representative in the chart, with both endpoint isomorphisms retained. -/
theorem exists_strictSliceMap_presentingEdge {S : SSet.{u}} {D : SSet.{u + 1}}
    [D.Quasicategory] (J : KanSliceBaseChange.nerve S ⟶ D) (hJ : categoricalEquivalences J)
    {a b : D _⦋0⦌} (e : Edge a b) :
    ∃ (U V : KanSlice S) (m : U.val ⟶ V.val),
      Nonempty (Arrow.mk (HomotopyCategory.homMk ((strictSliceEdge m).map J)) ≅
        Arrow.mk (HomotopyCategory.homMk e)) := by
  let G := mapHomotopyCategory J
  let : G.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hJ
  obtain ⟨k, ⟨h⟩⟩ := Functor.EssSurj.mem_essImage (F := G.mapArrow) (Arrow.mk (HomotopyCategory.homMk e))
  let C := lifted.{u,u+1} (KanSlice S)
  let U := coherentNerveVertexEquiv C (HomotopyCategory.objEquiv k.left)
  let V := coherentNerveVertexEquiv C (HomotopyCategory.objEquiv k.right)
  have hU : (coherentNerveVertexEquiv C).symm U = (HomotopyCategory.objEquiv k.left) := Equiv.symm_apply_apply _ _
  have hV : (coherentNerveVertexEquiv C).symm V = (HomotopyCategory.objEquiv k.right) := Equiv.symm_apply_apply _ _
  obtain ⟨s, hs⟩ := exists_edge_of_homotopyCategory_hom k.hom
  obtain ⟨m, hm⟩ := strictSliceEdge_surjective (s.ofEq hU.symm hV.symm)
  have hh : Arrow.mk (HomotopyCategory.homMk (strictSliceEdge m)) = k := by
    rw [hm]
    have h₁ : Arrow.mk (HomotopyCategory.homMk (s.ofEq hU.symm hV.symm)) =
        Arrow.mk (HomotopyCategory.homMk s) := by
      apply arrow_mk_homMk_eq_of_edge_eq
      rfl
    rw [h₁, hs]
    cases k
    rfl
  refine ⟨U, V, m, ⟨?_⟩⟩
  have hh' := congrArg G.mapArrow.obj hh
  change Arrow.mk (G.map (HomotopyCategory.homMk (strictSliceEdge m))) = _ at hh'
  rw [mapHomotopyCategory_map_homMk] at hh'
  exact eqToIso hh' ≪≫ h

set_option backward.isDefEq.respectTransparency false in
/-- A strict map realizing the supplied sphere unit in the provider's
target chart pulls back to the *source unit of the original boundary*.
The comparison uses the actual associated right functor of the supplied edge. -/
theorem exists_originalBoundarySourceUnitMate
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)) :
    let inY : pointSlice spaces.{u} y ⟶ _ :=
      eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
    let outX : _ ⟶ pointSlice spaces.{u} x :=
      eqToHom (congrArg simplicialOvercategory (endpoint_zero f))
    ∃ c : OriginalReindexingContract.Comparison (SSet.yonedaEquiv.symm f.edge) F,
      ∀ {U V : KanSliceBaseChange.KanSlice c.Y} (m : U.val ⟶ V.val),
        Nonempty (Arrow.mk (HomotopyCategory.homMk ((strictSliceEdge m).map c.target)) ≅
          Arrow.mk (HomotopyCategory.homMk ((τ.unit.map (sphereSliceProjection g)).map inY))) →
        Nonempty (Arrow.mk (HomotopyCategory.homMk
          ((strictSliceEdge (A := (KanSliceBaseChange.kanPullback c.f).obj U)
            (B := (KanSliceBaseChange.kanPullback c.f).obj V) ((Over.pullback c.f).map m)).map
              (c.source ≫ outX))) ≅ Arrow.mk (HomotopyCategory.homMk B.sourceUnit)) := by
  intro inY outX
  obtain ⟨c, hc⟩ := exists_boundaryMateWithStrictMap _ F hF
  refine ⟨c, fun {U V} m hm ↦ ?_⟩
  obtain ⟨mate⟩ := hc m
  obtain ⟨chart⟩ := hm
  let k := strictSliceEdge (A := (KanSliceBaseChange.kanPullback c.f).obj U)
    (B := (KanSliceBaseChange.kanPullback c.f).obj V) ((Over.pullback c.f).map m)
  let θ := τ.unit.map (sphereSliceProjection g)
  have h₁ : Arrow.mk (HomotopyCategory.homMk (((strictSliceEdge m).map c.target).map (F ≫ outX))) =
      Arrow.mk (HomotopyCategory.homMk (((strictSliceEdge m).map (c.target ≫ F)).map outX)) := by
    rw [boundaryArrow_map_comp, boundaryArrow_map_comp, Category.assoc]
  have h₂ : Arrow.mk (HomotopyCategory.homMk ((θ.map inY).map (F ≫ outX))) =
      Arrow.mk (HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback f F))) := by
    rw [boundaryArrow_map_comp]
    rfl
  let : IsIso (HomotopyCategory.homMk B.comparison) := B.comparison_isIso
  have h₃ : Arrow.mk (HomotopyCategory.homMk B.sourceUnit) ≅
      Arrow.mk (HomotopyCategory.homMk (originalSphereUnit τ (typedSlicePullback f F))) :=
    Arrow.isoMk' _ _ (asIso (HomotopyCategory.homMk B.comparison)) (Iso.refl _) (by
      simpa only [asIso_hom, Iso.refl_hom, Category.comp_id] using
        HomotopyCategory.homMk_comp_homMk B.sourceUnitTriangle)
  exact ⟨(eqToIso (boundaryArrow_map_comp k c.source outX)).symm ≪≫
    mapBoundaryArrowIso outX mate ≪≫ (eqToIso h₁).symm ≪≫
    mapBoundaryArrowIso (F ≫ outX) chart ≪≫ eqToIso h₂ ≪≫ h₃.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual source unit admits a strict pullback presentation with
the target-side arrow presenting the supplied sphere unit. -/
theorem exists_strictPullback_presentingOriginalBoundarySourceUnit
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F)) :
    let inY : pointSlice spaces.{u} y ⟶ _ :=
      eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
    let outX : _ ⟶ pointSlice spaces.{u} x :=
      eqToHom (congrArg simplicialOvercategory (endpoint_zero f))
    ∃ (c : OriginalReindexingContract.Comparison (SSet.yonedaEquiv.symm f.edge) F)
      (U V : KanSliceBaseChange.KanSlice c.Y) (m : U.val ⟶ V.val),
      Nonempty (Arrow.mk (HomotopyCategory.homMk ((strictSliceEdge m).map c.target)) ≅
        Arrow.mk (HomotopyCategory.homMk ((τ.unit.map (sphereSliceProjection g)).map inY))) ∧
      Nonempty (Arrow.mk (HomotopyCategory.homMk
        ((strictSliceEdge (A := (KanSliceBaseChange.kanPullback c.f).obj U)
          (B := (KanSliceBaseChange.kanPullback c.f).obj V) ((Over.pullback c.f).map m)).map
            (c.source ≫ outX))) ≅ Arrow.mk (HomotopyCategory.homMk B.sourceUnit)) := by
  intro inY outX
  let : (simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨c, hc⟩ := exists_originalBoundarySourceUnitMate F hF B
  obtain ⟨U, V, m, hm⟩ := exists_strictSliceMap_presentingEdge c.target c.targetEquivalence
    ((τ.unit.map (sphereSliceProjection g)).map inY)
  exact ⟨c, U, V, m, hm, hc m hm⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
