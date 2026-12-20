module

public import HigherToposTheory.Chapter5.LastHornCoherentPathImage
public import HigherToposTheory.Chapter5.LastHornCubeExtension
public import HigherToposTheory.Chapter2.TopologicalNerveCounit
public import HigherToposTheory.Chapter5.FilteredBoundaryHorns
public import HigherToposTheory.Chapter5.TopologicalNerveSmallLastHorns
public import HigherToposTheory.Chapter5.FilteredTopologicalCategories
public import HigherToposTheory.Chapter5.RealizedCoherentBoundary
public import LeanFormalizations.Quasicategories.FilteredBoundaryCones
import HigherToposTheory.Chapter1.CubeBoundaryExtension
import HigherToposTheory.Chapter1.RealizedOpenCells
import HigherToposTheory.Chapter1.TopologicalNerveQuasicategory
import all HigherToposTheory.Chapter2.NCategoryTruncation
import all HigherToposTheory.Chapter5.LastHornCubeExtension
import all HigherToposTheory.Chapter1.TopologicalHomotopyCategory
import all HigherToposTheory.Chapter1.CGGeometricRealization
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts
import all HigherToposTheory.Chapter1.CoherentBoundaryPaths
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.RealizedBooleanCube
import all HigherToposTheory.Chapter5.LastHornPathCategory
import all HigherToposTheory.Chapter5.LastHornCoherentPathImage

/-!
# Endpoint coordinates of the realized last horn

The restricted path hom from the first to the last vertex maps into the
earlier-coordinate boundary cylinder and the lower penultimate face of the
ambient cube. This is the face correction in
[Hub #2379](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2379)
to the proof of HTT Proposition 5.3.1.15, printed p. 385.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial Topology MonoidalCategory

universe u v w

namespace HigherToposTheory.TopologicalCategory

open LastHornCubeExtension RealizedBooleanCube

private theorem exists_lastHornCylinderExtension {C : TopologicalCategory.{u, v}}
    (h : C.IsFiltered) (m : ℕ) {x y : C}
    (f : C(Cube.boundary (Fin (m + 1)), homSpace x y)) :
    ∃ (z : C) (p : homSpace y z)
      (G : C(|(boundaryCylinderWithLowerFace.{u} (m + 1) : SSet.{u})|, homSpace x z)),
      G.comp (realizedCylinderInclusion (m + 1)) =
        realizedBoundaryMap (m + 1) ((postcomposeHomSpace x p).comp f) := by
  let e := ContinuousMap.ofClass (CubeBoundarySphere.cubeBoundaryToSphere m).symm
  obtain ⟨z, p, p₀, hp⟩ := h.2 x y m (f.comp e)
  refine ⟨z, p, (exists_realized_extension_iff _).2 ?_⟩
  exact (CubeBoundarySphere.homotopic_const_iff_exists_cube_extension m
    ((postcomposeHomSpace x p).comp f)).mp ⟨p₀, hp⟩

end HigherToposTheory.TopologicalCategory

namespace HigherToposTheory.LastHornPathCategory

open CoherentBoundary
open RealizedBooleanCube (boundaryCylinderWithLowerFace boundaryCylinderWithLowerFaceHomeo)

noncomputable section

private theorem interiorVertex_lt_penultimate_iff (m : ℕ) (i : Fin (m + 1)) :
    interiorVertex (ULift.up.{u} i) < penultimate m ↔ i.val < m := by
  change i.val + 1 < m + 1 ↔ i.val < m
  omega

private theorem interiorVertex_last (m : ℕ) :
    interiorVertex (ULift.up.{u} (Fin.last m)) = penultimate m := by
  apply ULift.ext
  apply Fin.ext
  rfl

private theorem mem_boundaryCylinder (m : ℕ) {q : SimplexCategoryᵒᵖ}
    (s : (simplicialCube.{u} (m + 1)).obj q) :
    s ∈ (RealizedBooleanCube.boundaryCylinder m).obj q ↔
      ∃ i : Fin m, ULift.up i.castSucc ∉ (s.obj (Fin.last _)) ∨
        ULift.up i.castSucc ∈ (s.obj 0) := by
  simp only [RealizedBooleanCube.boundaryCylinder, RealizedBooleanCube.selectedFaces,
    Subfunctor.iSup_obj, Set.mem_iUnion, RealizedBooleanCube.earlierFaces, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, rfl⟩, h⟩
    cases b
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨_, ⟨(i, false), rfl⟩, h⟩
    · exact ⟨_, ⟨(i, true), rfl⟩, h⟩

private theorem earlier_iff_mem_boundaryCylinder (m : ℕ) {q : SimplexCategoryᵒᵖ}
    (x : (ambientHom (⊥ : Vertex.{u} m) ⊤).obj q) :
    (∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
      (k ∉ (x.obj (Fin.last _)).I ∨ k ∈ (x.obj 0).I)) ↔
    (endpointCubeIso (m + 1)).hom.app q x ∈ (RealizedBooleanCube.boundaryCylinder m).obj q := by
  rw [mem_boundaryCylinder]
  have hi (i : Fin m) :
      (ULift.up i.castSucc ∉ (((endpointCubeIso (m + 1)).hom.app q x).obj (Fin.last _)) ∨
        ULift.up i.castSucc ∈ (((endpointCubeIso (m + 1)).hom.app q x).obj 0)) ↔
      (interiorVertex (ULift.up i.castSucc) ∉ (x.obj (Fin.last _)).I ∨
        interiorVertex (ULift.up i.castSucc) ∈ (x.obj 0).I) :=
    or_congr (not_congr (endpointCubeIso_app_mem x _ _)) (endpointCubeIso_app_mem x _ _)
  constructor
  · rintro ⟨k, hk, hk', h⟩
    obtain ⟨i, rfl⟩ := exists_interiorVertex hk (hk'.trans (penultimate_lt_top.{u} m))
    have hlt := (interiorVertex_lt_penultimate_iff.{u} m i.down).mp hk'
    let j : Fin m := ⟨i.down.val, hlt⟩
    have hji : ULift.up j.castSucc = i := ULift.ext (Fin.ext rfl)
    exact ⟨j, (hi j).mpr (hji.symm ▸ h)⟩
  · rintro ⟨i, h⟩
    exact ⟨_, (interiorVertex_bounds (ULift.up i.castSucc)).1,
      (interiorVertex_lt_penultimate_iff.{u} m i.castSucc).mpr i.isLt, (hi i).mp h⟩

private theorem extremeHom_preimage (m : ℕ) :
    pathHom (⊥ : Vertex.{u} m) ⊤ =
      (boundaryCylinderWithLowerFace m).preimage (endpointCubeIso.{u} (m + 1)).hom := by
  ext q x
  rw [mem_pathHom_extreme_iff, SSet.Subcomplex.preimage_obj]
  change _ ↔ (endpointCubeIso (m + 1)).hom.app q x ∈ (boundaryCylinderWithLowerFace m).obj q
  rw [RealizedBooleanCube.boundaryCylinderWithLowerFace, Subfunctor.max_obj, Set.mem_union]
  refine or_congr (earlier_iff_mem_boundaryCylinder m x) ?_
  change penultimate m ∉ (x.obj (Fin.last _)).I ↔
    (endpointCubeIso (m + 1)).hom.app q x ∈ (simplicialCubeLowerFace (Fin.last m)).obj q
  rw [← interiorVertex_last]
  exact (not_congr (endpointCubeIso_app_mem x _ _)).symm

/-- The endpoint hom in the restricted path category is the actual
simplicial boundary cylinder with the lower face added. -/
def endpointIso (m : ℕ) :
    ((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩) ≅
      (boundaryCylinderWithLowerFace m : SSet.{u}) :=
  Subcomplex.eqToIso (extremeHom_preimage m) ≪≫
    subcomplexPreimageIso (endpointCubeIso (m + 1)) _

/-- The endpoint chart uses the same ambient coordinate map as the ordinal simplex. -/
theorem endpointIso_ι (m : ℕ) :
    (endpointIso.{u} m).hom ≫ (boundaryCylinderWithLowerFace m).ι =
      (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ (endpointCubeIso (m + 1)).hom := by
  simp only [endpointIso, Iso.trans_hom, Category.assoc, subcomplexPreimageIso,
    subcomplexComparison_ι]
  rfl

/-- Path-model composition through a specified intermediate vertex from the first vertex
to the apex. -/
abbrev endpointComp (m : ℕ) (y : Vertex.{u} m) :=
  eComp SSet.{u} (⟨⊥⟩ : PathModel.{u} m) ⟨y⟩ ⟨⊤⟩

set_option backward.isDefEq.respectTransparency false in
private theorem endpointComp_range (m : ℕ) {y : Vertex.{u} m} (hy₀ : ⊥ < y) (hy₁ : y < ⊤) :
    Subcomplex.range (endpointComp m y ≫ (endpointIso m).hom ≫
      (boundaryCylinderWithLowerFace m).ι) ≤ RealizedBooleanCube.boundaryCylinder m := by
  rw [endpointIso_ι, ← Category.assoc, (inclusion m).map_comp]
  rintro q _ ⟨⟨s, t⟩, rfl⟩
  exact (earlier_iff_mem_boundaryCylinder m _).mp (extreme_comp_earlier m hy₀ hy₁ s t)

/-- A genuine endpoint composite factors through the actual earlier-coordinate cylinder. -/
def endpointCompToCylinder (m : ℕ) {y : Vertex.{u} m} (hy₀ : ⊥ < y) (hy₁ : y < ⊤) :
    ((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨y⟩) ⊗
      ((⟨y⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩) ⟶
      (RealizedBooleanCube.boundaryCylinder m : SSet.{u}) :=
  Subcomplex.lift _ (endpointComp_range m hy₀ hy₁)

@[reassoc]
theorem endpointCompToCylinder_inclusion (m : ℕ) {y : Vertex.{u} m} (hy₀ : ⊥ < y) (hy₁ : y < ⊤) :
    endpointCompToCylinder m hy₀ hy₁ ≫
      Subcomplex.homOfLE (RealizedBooleanCube.boundaryCylinder_le_boundaryCylinderWithLowerFace m) =
      endpointComp m y ≫ (endpointIso m).hom := by
  apply (cancel_mono (boundaryCylinderWithLowerFace m).ι).mp
  rw [Category.assoc, Subcomplex.homOfLE_ι]
  exact Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
/-- For composites through the penultimate vertex, the last coordinate is one at
every value of the realization parameter. The other boundary coordinate is
supplied by `endpointCompToCylinder`. -/
theorem endpointComp_penultimate_upper (m : ℕ)
    (z : |((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨penultimate m⟩) ⊗
      ((⟨penultimate m⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩)|) :
    RealizedBooleanCube.homeo (m + 1) (toTop.map (endpointComp m (penultimate m) ≫
      (endpointIso m).hom ≫ (boundaryCylinderWithLowerFace m).ι) z) (Fin.last m) = 1 := by
  let f := endpointComp m (penultimate.{u} m) ≫
    (endpointIso m).hom ≫ (boundaryCylinderWithLowerFace m).ι
  have hf : Subcomplex.range f ≤ RealizedBooleanCube.face (Fin.last m) true := by
    dsimp only [f]
    rw [endpointIso_ι, ← Category.assoc, (inclusion m).map_comp]
    rintro q _ ⟨⟨s, t⟩, rfl⟩
    change ULift.up (Fin.last m) ∈ ((endpointCubeIso (m + 1)).hom.app q
      (compose s.val t.val)).obj 0
    apply (endpointCubeIso_app_mem _ _ _).mpr
    rw [interiorVertex_last]
    exact Or.inl (s.val.obj 0).right
  have hr : toTop.map f z ∈ Set.range (toTop.map (RealizedBooleanCube.face (Fin.last m) true).ι) := by
    refine ⟨toTop.map (Subcomplex.lift f hf) z, ?_⟩
    rw [← toTop.map_comp_apply, Subcomplex.lift_ι]
  rw [RealizedBooleanCube.range_face] at hr
  exact hr

/-- The realized endpoint hom has the corrected topological coordinate chart. -/
def endpointHomeo (m : ℕ) :
    |((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩)| ≃ₜ
      LastHornCubeExtension.cylinderWithLowerFace m :=
  (TopCat.homeoOfIso (toTop.mapIso (endpointIso m))).trans
    (boundaryCylinderWithLowerFaceHomeo m)

open LastHornCoherentPathLifts

/-- Every simplex in a restricted path hom has a lift to the actual
coherent last horn. -/
theorem toPathModel_map_epi (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    Epi ((toPathModel m).map a b) := by
  suffices ∀ q, Epi (((toPathModel m).map a b).app q) from NatTrans.epi_of_epi_app _
  intro q
  apply (epi_iff_surjective _).mpr
  intro y
  have h := range_toThickening_map m a b
  rw [← toPathModel_comp m] at h
  let A := pathHom ((toPathModel m).obj a).label ((toPathModel m).obj b).label
  change Subcomplex.range ((toPathModel m).map a b ≫ A.ι) = A at h
  have hy : y.val ∈ (Subcomplex.range ((toPathModel m).map a b ≫ A.ι)).obj q := by
    rw [h]
    exact y.prop
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- The actual first-to-last horn hom maps onto the corrected simplicial
union, through the mounted restricted path model. -/
def actualEndpointMap (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}))
    (ha : ((toPathModel m).obj a).label = ⊥) (hb : ((toPathModel m).obj b).label = ⊤) :
    (a ⟶[SSet.{u}] b) ⟶ (boundaryCylinderWithLowerFace m : SSet.{u}) :=
  (toPathModel m).map a b ≫
    eqToHom (congrArg₂ (fun x y : Vertex.{u} m => (PathModel.mk x ⟶[SSet.{u}] PathModel.mk y)) ha hb) ≫
    (endpointIso m).hom

set_option backward.isDefEq.respectTransparency false in
theorem actualEndpointMap_epi (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) (ha hb) :
    Epi (actualEndpointMap m a b ha hb) := by
  let : Epi ((toPathModel m).map a b) := toPathModel_map_epi m a b
  unfold actualEndpointMap
  infer_instance

private theorem endpointTransport (m : ℕ) (x y : Vertex.{u} m)
    (hx : x = ⊥) (hy : y = ⊤) :
    eqToHom (congrArg₂ (fun x y : Vertex.{u} m =>
      (PathModel.mk x ⟶[SSet.{u}] PathModel.mk y)) hx hy) ≫
      (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ =
      (inclusion m).map ⟨x⟩ ⟨y⟩ ≫ eqToHom (congrArg₂ ambientHom hx hy) := by
  subst x
  subst y
  change 𝟙 _ ≫ (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ = (inclusion m).map ⟨⊥⟩ ⟨⊤⟩ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

theorem toPathModel_obj_label (m : ℕ)
    (a : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u})) :
    ((toPathModel m).obj a).label = ((toThickening m).obj a).as :=
  congrArg (fun F : _ ⟶ cosimplicialThickening.obj ⦋m + 2⦌ => (F.obj a).as)
    (toPathModel_comp m)

set_option backward.isDefEq.respectTransparency false in
/-- The actual endpoint map followed by inclusion of the selected faces
is the original coherent horn map in the ambient cube coordinates. -/
theorem actualEndpointMap_ι (m : ℕ)
    (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}))
    (ha : ((toPathModel m).obj a).label = ⊥) (hb : ((toPathModel m).obj b).label = ⊤) :
    actualEndpointMap m a b ha hb ≫ (boundaryCylinderWithLowerFace m).ι =
      (toThickening m).map a b ≫
        eqToHom (congrArg₂ ambientHom ((toPathModel_obj_label m a).symm.trans ha)
          ((toPathModel_obj_label m b).symm.trans hb)) ≫ (endpointCubeIso (m + 1)).hom := by
  unfold actualEndpointMap
  simp only [Category.assoc, endpointIso_ι]
  have he := endpointTransport m _ _ ha hb
  rw [← Category.assoc (eqToHom _) ((inclusion m).map _ _) (endpointCubeIso _).hom, he]
  simp only [Category.assoc]
  let F := toPathModel m ≫ inclusion m
  let H := toThickening m
  have hFH : F = H := toPathModel_comp m
  let e : (F.obj a ⟶[SSet.{u}] F.obj b) = (H.obj a ⟶[SSet.{u}] H.obj b) :=
    congrArg (fun G : _ ⟶ cosimplicialThickening.obj ⦋m + 2⦌ =>
      G.obj a ⟶[SSet.{u}] G.obj b) hFH
  have he' : F.map a b ≫ eqToHom e = H.map a b := map_eq_of_functor_eq hFH a b
  let e' := congrArg₂ ambientHom ((toPathModel_obj_label m a).symm.trans ha)
    ((toPathModel_obj_label m b).symm.trans hb)
  change F.map a b ≫ eqToHom (congrArg₂ ambientHom ha hb) ≫ (endpointCubeIso _).hom =
    H.map a b ≫ eqToHom e' ≫ (endpointCubeIso _).hom
  rw [← he', Category.assoc, ← Category.assoc (eqToHom e), eqToHom_trans]

/-- On realization, every point of the corrected coordinate region is
represented by a point in the actual coherent horn hom. -/
theorem actualEndpointMap_realized_surjective (m : ℕ) (a b : coherentRealization.obj (Λ[m + 2, Fin.last (m + 2)] : SSet.{u}))
    (ha hb) : Function.Surjective (toTop.map (actualEndpointMap m a b ha hb)) := by
  let f := actualEndpointMap m a b ha hb
  let : Epi f := actualEndpointMap_epi m a b ha hb
  intro y
  obtain ⟨d, s, w, rfl⟩ := exists_realizationPoint y
  obtain ⟨t, rfl⟩ := (epi_iff_surjective (f.app (op ⦋d⦌))).mp inferInstance s
  exact ⟨realizationPoint t w, realizationPoint_naturality f t w⟩

open LeanFormalizations.Quasicategories (boundaryToLastHorn boundaryToLastHorn_comp_ι)

private abbrev prefixOrdinal (m : ℕ) :=
  cosimplicialThickening.{u}.map (SimplexCategory.δ (Fin.last (m + 2)))

private theorem prefixOrdinal_label (m : ℕ)
    (a : cosimplicialThickening.{u}.obj ⦋m + 1⦌) :
    ((prefixOrdinal m).obj a).as.down = a.as.down.castSucc := by
  change (Fin.last (m + 2)).succAbove a.as.down = _
  exact Fin.succAbove_last_apply _

private theorem mem_prefixEndpoint {m : ℕ} {x y : Vertex.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (ambientHom x y).obj q) (h : x = ⊥ ∧ y = penultimate m)
    (hs : ∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
        (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I)) : s ∈ (pathHom x y).obj q := by
  obtain ⟨rfl, rfl⟩ := h
  exact (mem_pathHom_penultimate_iff m s).mpr hs

set_option backward.isDefEq.respectTransparency false in
private theorem prefixOrdinal_mem (m : ℕ) (a b : pathModel.{u} m) :
    Subcomplex.range ((pathInclusion m ≫ prefixOrdinal m).map a b) ≤
      pathHom ((prefixOrdinal m).obj ⟨a.as⟩).as ((prefixOrdinal m).obj ⟨b.as⟩).as := by
  rintro q _ ⟨s, rfl⟩
  let F := prefixOrdinal.{u} m
  let x := (F.obj ⟨a.as⟩).as
  let y := (F.obj ⟨b.as⟩).as
  have hy : y ≠ ⊤ := by
    intro h
    have hh := congrArg ULift.down h
    change ((prefixOrdinal m).obj ⟨b.as⟩).as.down = Fin.last (m + 2) at hh
    rw [prefixOrdinal_label] at hh
    exact (Fin.castSucc_lt_last b.as.down).ne hh
  by_cases h : x = ⊥ ∧ y = penultimate m
  · have ha : a.as = ⊥ := by
      apply ULift.ext
      apply Fin.castSucc_injective (m + 2)
      exact (prefixOrdinal_label m ⟨a.as⟩).symm.trans (congrArg ULift.down h.1)
    have hb : b.as = ⊤ := by
      apply ULift.ext
      apply Fin.castSucc_injective (m + 2)
      exact (prefixOrdinal_label m ⟨b.as⟩).symm.trans (congrArg ULift.down h.2)
    have ha' : a = ⟨⊥⟩ := congrArg (fun v => TauCeti.HornThickening.mk v) ha
    have hb' : b = ⟨⊤⟩ := congrArg (fun v => TauCeti.HornThickening.mk v) hb
    subst a
    subst b
    change (F.map ⟨⊥⟩ ⟨⊤⟩).app q s.val ∈ (pathHom x y).obj q
    -- Fixed and omitted earlier vertices remain fixed and omitted under the prefix inclusion.
    let t : ((SimplicialThickening.mk (⊥ : Vertices.{u} m)) ⟶[SSet.{u}] .mk ⊤).obj q := s.val
    have hs : t ∈ (TauCeti.hornHom (⊥ : Vertices.{u} m) ⊥ ⊤).obj q := s.prop
    rw [TauCeti.hornHom_bot_top, TauCeti.mem_hornPaths_iff] at hs
    let ι : Vertices.{u} m → Vertex.{u} m := (SimplexCategory.δ (Fin.last (m + 2))).toOrderHom.uliftMap
    have hi (v : Vertices.{u} m) : (ι v).down = v.down.castSucc := prefixOrdinal_label m ⟨v⟩
    have hinj : Function.Injective ι := fun v w e =>
      ULift.ext (Fin.castSucc_injective _ ((hi v).symm.trans ((congrArg ULift.down e).trans (hi w))))
    have hbounds (k : Vertices.{u} m) (hl : ⊥ < k) (hu : k < ⊤) :
        (⊥ : Vertex.{u} m) < ι k ∧ ι k < penultimate m := by
      change 0 < (ι k).down.val ∧ (ι k).down.val < m + 1
      rw [hi]
      exact ⟨hl, hu⟩
    apply mem_prefixEndpoint _ h
    rcases hs with ⟨k, hl, hu, _, hk⟩ | ⟨k, hl, hu, hk⟩
    · exact ⟨ι k, (hbounds k hl hu).1, (hbounds k hl hu).2,
        Or.inl (fun ⟨t, ht, htk⟩ => hk (hinj htk ▸ ht))⟩
    · exact ⟨ι k, (hbounds k hl hu).1, (hbounds k hl hu).2, Or.inr ⟨k, hk, rfl⟩⟩
  · rw [pathHom_eq_top h (fun he => hy he.2)]
    trivial

set_option backward.isDefEq.respectTransparency false in
/-- The boundary path category embeds in the old vertices of the last-horn
path category by the last ordinal coface. -/
def includeBoundary (m : ℕ) :
    pathModel.{u} m ⟶ EnrichedCat.of SSet.{u} (PathModel.{u} m) where
  obj a := ⟨((prefixOrdinal m).obj ⟨a.as⟩).as⟩
  map a b := Subcomplex.lift _ (prefixOrdinal_mem m a b)
  map_id a := by
    let F := pathInclusion.{u} m ≫ prefixOrdinal m
    change _ = Subcomplex.lift _ (range_id_le_pathHom (F.obj a).as)
    apply (cancel_mono (pathHom (F.obj a).as (F.obj a).as).ι).mp
    simp only [Category.assoc, Subcomplex.lift_ι]
    exact F.map_id a
  map_comp a b c := by
    let F := pathInclusion.{u} m ≫ prefixOrdinal m
    let A := pathHom (F.obj a).as (F.obj b).as
    let B := pathHom (F.obj b).as (F.obj c).as
    let D := pathHom (F.obj a).as (F.obj c).as
    let f : (a ⟶[SSet.{u}] b) ⟶ A := Subcomplex.lift _ (prefixOrdinal_mem m a b)
    let g : (b ⟶[SSet.{u}] c) ⟶ B := Subcomplex.lift _ (prefixOrdinal_mem m b c)
    let h : (a ⟶[SSet.{u}] c) ⟶ D := Subcomplex.lift _ (prefixOrdinal_mem m a c)
    let e := eComp SSet.{u} (F.obj a) (F.obj b) (F.obj c)
    let k : (A.toSSet ⊗ B.toSSet) ⟶ D :=
      Subcomplex.lift _ (range_comp_le_pathHom (F.obj a).as (F.obj b).as (F.obj c).as)
    apply (cancel_mono D.ι).mp
    change (eComp SSet.{u} a b c ≫ h) ≫ D.ι = ((f ⊗ₘ g) ≫ k) ≫ D.ι
    have hf : f ≫ A.ι = F.map a b := Subcomplex.lift_ι _ _
    have hg : g ≫ B.ι = F.map b c := Subcomplex.lift_ι _ _
    have hh : h ≫ D.ι = F.map a c := Subcomplex.lift_ι _ _
    have hk : k ≫ D.ι = (A.ι ⊗ₘ B.ι) ≫ e := Subcomplex.lift_ι _ _
    rw [Category.assoc, Category.assoc, hh, hk, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, hf, hg]
    exact F.map_comp a b c

set_option backward.isDefEq.respectTransparency false in
private theorem includeBoundary_comp (m : ℕ) :
    includeBoundary.{u} m ≫ inclusion m = pathInclusion m ≫ prefixOrdinal m := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun a b => ?_
  rw [eqToHom_refl, Category.comp_id]
  exact Subcomplex.lift_ι _ (prefixOrdinal_mem m a b)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the horn path comparison along the actual base boundary
is the prefix inclusion of the boundary path category. -/
theorem boundaryToLastHorn_toPathModel (m : ℕ) :
    coherentRealization.map (boundaryToLastHorn.{u} (m + 1)) ≫ toPathModel m =
      fromCoherentBoundary m ≫ includeBoundary m := by
  apply (cancel_mono (C := SmallSimplicialCategory.{u}) (inclusion m)).mp
  rw [Category.assoc, toPathModel_comp, Category.assoc, includeBoundary_comp,
    ← Category.assoc, fromCoherentBoundary_comp]
  unfold toThickening
  rw [← coherentRealization.map_comp_assoc, boundaryToLastHorn_comp_ι,
    coherentRealization.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun f => coherentRealization.map (boundary (m + 1)).ι ≫ f)
    (coherentRealizationStdSimplexIso.hom.naturality (SimplexCategory.δ (Fin.last (m + 2))))

/-! ## Projection to the boundary path category -/

private abbrev collapseOrdinal (m : ℕ) :=
  cosimplicialThickening.{u}.map (SimplexCategory.σ (Fin.last (m + 1)))

private abbrev collapseLabel (m : ℕ) : Vertex.{u} m →o Vertices.{u} m :=
  (SimplexCategory.σ (Fin.last (m + 1))).toOrderHom.uliftMap

@[simp] private theorem collapseLabel_castSucc (m : ℕ) (k : Fin (m + 2)) :
    collapseLabel.{u} m (ULift.up k.castSucc) = ULift.up k :=
  ULift.ext Fin.predAbove_last_castSucc

@[simp] private theorem collapseLabel_top (m : ℕ) :
    collapseLabel.{u} m ⊤ = ⊤ :=
  ULift.ext Fin.predAbove_right_last

@[simp] private theorem collapseLabel_bot (m : ℕ) :
    collapseLabel.{u} m ⊥ = ⊥ :=
  collapseLabel_castSucc m 0

@[simp] private theorem collapseLabel_penultimate (m : ℕ) :
    collapseLabel.{u} m (penultimate m) = ⊤ :=
  collapseLabel_castSucc m (Fin.last (m + 1))

private theorem collapseLabel_eq_earlier_iff (m : ℕ) (x : Vertex.{u} m)
    (k : Vertices.{u} m) (hk : k < ⊤) :
    collapseLabel m x = k ↔ x = ULift.up k.down.castSucc := by
  obtain ⟨x⟩ := x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · change collapseLabel m ⊤ = k ↔ ULift.up (Fin.last (m + 2)) = _
    rw [collapseLabel_top]
    exact iff_of_false hk.ne' (fun h => (Fin.castSucc_lt_last k.down).ne (congrArg ULift.down h).symm)
  · rw [collapseLabel_castSucc]
    exact ⟨fun h => congrArg (fun i : Vertices.{u} m => ULift.up i.down.castSucc) h,
      fun h => ULift.ext ((Fin.castSucc_injective _) (congrArg ULift.down h))⟩

private theorem collapseLabel_bot_iff (m : ℕ) (x : Vertex.{u} m) :
    collapseLabel m x = ⊥ ↔ x = ⊥ :=
  collapseLabel_eq_earlier_iff m x ⊥ bot_lt_top

private theorem collapseLabel_top_iff (m : ℕ) (x : Vertex.{u} m) :
    collapseLabel m x = ⊤ ↔ x = penultimate m ∨ x = ⊤ := by
  obtain ⟨x⟩ := x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · change collapseLabel.{u} m ⊤ = ⊤ ↔ (⊤ : Vertex.{u} m) = penultimate m ∨ ⊤ = ⊤
    simp
  · rw [collapseLabel_castSucc]
    refine ⟨fun h => Or.inl (congrArg (fun k : Vertices.{u} m => ULift.up k.down.castSucc) h), ?_⟩
    rintro (h | h)
    · exact ULift.ext ((Fin.castSucc_injective _) (congrArg ULift.down h))
    · exact ((Fin.castSucc_lt_last i).ne (congrArg ULift.down h)).elim

private abbrev boundaryObject (m : ℕ) (a : PathModel.{u} m) : pathModel.{u} m :=
  ⟨collapseLabel m a.label⟩

private abbrev projectionToOrdinal (m : ℕ) :
    EnrichedCat.of SSet.{u} (PathModel.{u} m) ⟶ cosimplicialThickening.obj ⦋m + 1⦌ :=
  inclusion m ≫ collapseOrdinal m

private abbrev projectedChain (m : ℕ) {a b : PathModel.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (a ⟶[SSet.{u}] b).obj q) :
    (nerve (SimplicialThickening.Path (collapseLabel m a.label) (collapseLabel m b.label))).obj q :=
  ((projectionToOrdinal m).map a b).app q s

private theorem collapse_mem_earlier (m : ℕ) {a b : PathModel.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (a ⟶[SSet.{u}] b).obj q) (j : Fin (q.unop.len + 1))
    (k : Vertices.{u} m) (hk : k < ⊤) :
    k ∈ ((projectedChain m s).obj j).I ↔
      ULift.up k.down.castSucc ∈ (s.val.obj j).I := by
  change k ∈ collapseLabel m '' (s.val.obj j).I ↔ _
  constructor
  · rintro ⟨l, hl, e⟩
    exact (collapseLabel_eq_earlier_iff m l k hk).mp e ▸ hl
  · intro h
    exact ⟨_, h, collapseLabel_castSucc m k.down⟩

private theorem boundary_mem_of_earlier {m : ℕ} {a b : pathModel.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (nerve (SimplicialThickening.Path a.as b.as)).obj q)
    (h : a.as = ⊥ ∧ b.as = ⊤)
    (hs : ∃ k, (⊥ : Vertices.{u} m) < k ∧ k < ⊤ ∧
      (k ∉ (s.obj (Fin.last _)).I ∨ k ∈ (s.obj 0).I)) :
    s ∈ (TauCeti.hornHom (⊥ : Vertices.{u} m) a.as b.as).obj q := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  change a = ⊥ ∧ b = ⊤ at h
  obtain ⟨rfl, rfl⟩ := h
  rw [TauCeti.hornHom_bot_top, TauCeti.mem_hornPaths_iff]
  rcases hs with ⟨k, hl, hu, hn | hp⟩
  · exact Or.inl ⟨k, hl, hu, hl.ne', hn⟩
  · exact Or.inr ⟨k, hl, hu, hp⟩

private theorem projected_mem_of_earlier (m : ℕ) {a b : PathModel.{u} m} {q : SimplexCategoryᵒᵖ}
    (s : (a ⟶[SSet.{u}] b).obj q)
    (hs : ∃ k, (⊥ : Vertex.{u} m) < k ∧ k < penultimate m ∧
      (k ∉ (s.val.obj (Fin.last _)).I ∨ k ∈ (s.val.obj 0).I)) :
    ((projectionToOrdinal m).map a b).app q s ∈
      (TauCeti.hornHom (⊥ : Vertices.{u} m) (boundaryObject m a).as (boundaryObject m b).as).obj q := by
  by_cases h : (boundaryObject m a).as = ⊥ ∧ (boundaryObject m b).as = ⊤
  · obtain ⟨k, hl, hu, hk⟩ := hs
    have hlt : k.down.val < m + 1 := hu
    let i : Vertices.{u} m := ULift.up ⟨k.down.val, by omega⟩
    have hi : ULift.up i.down.castSucc = k := ULift.ext (Fin.ext rfl)
    have hi₀ : ⊥ < i := hl
    have hi₁ : i < ⊤ := hu
    exact boundary_mem_of_earlier _ h ⟨i, hi₀, hi₁,
      (or_congr (not_congr (collapse_mem_earlier m s _ i hi₁))
        (collapse_mem_earlier m s _ i hi₁)).mpr (hi.symm ▸ hk)⟩
  · rw [TauCeti.hornHom_eq_top _ h]
    trivial

private theorem projected_mem (m : ℕ) {a b : PathModel.{u} m} {q : SimplexCategoryᵒᵖ}
    (h : ¬(a.label = ⊥ ∧ b.label = ⊤)) (s : (a ⟶[SSet.{u}] b).obj q) :
    ((projectionToOrdinal m).map a b).app q s ∈
      (TauCeti.hornHom (⊥ : Vertices.{u} m) (boundaryObject m a).as (boundaryObject m b).as).obj q := by
  by_cases h' : collapseLabel m a.label = ⊥ ∧ collapseLabel m b.label = ⊤
  · obtain ⟨⟨a⟩, ⟨b⟩⟩ := a, b
    obtain rfl := (collapseLabel_bot_iff m a).mp h'.1
    rcases (collapseLabel_top_iff m b).mp h'.2 with rfl | rfl
    · exact projected_mem_of_earlier m s ((mem_pathHom_penultimate_iff m s.val).mp s.prop)
    · exact (h ⟨rfl, rfl⟩).elim
  · rw [TauCeti.hornHom_eq_top _ h']
    trivial

private def projectPath (m : ℕ) {a b : PathModel.{u} m} (h : ¬(a.label = ⊥ ∧ b.label = ⊤)) :
    (a ⟶[SSet.{u}] b) ⟶ (boundaryObject m a ⟶[SSet.{u}] boundaryObject m b) :=
  Subcomplex.lift ((projectionToOrdinal m).map a b)
    (by rintro q _ ⟨s, rfl⟩; exact projected_mem m h s)

private theorem projectPath_ι (m : ℕ) {a b : PathModel.{u} m} (h : ¬(a.label = ⊥ ∧ b.label = ⊤)) :
    projectPath m h ≫ (pathInclusion m).map (boundaryObject m a) (boundaryObject m b) =
      (projectionToOrdinal m).map a b :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
private theorem projectPath_id (m : ℕ) (a : PathModel.{u} m)
    (h : ¬(a.label = ⊥ ∧ a.label = ⊤)) :
    eId SSet.{u} a ≫ projectPath m h = eId SSet.{u} (boundaryObject m a) := by
  let j := (pathInclusion m).map (boundaryObject m a) (boundaryObject m a)
  have : Mono j := by
    change Mono (TauCeti.hornHom (⊥ : Vertices.{u} m) _ _).ι
    infer_instance
  apply (cancel_mono j).mp
  rw [Category.assoc, projectPath_ι, (projectionToOrdinal m).map_id]
  exact ((pathInclusion m).map_id _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem projectPath_comp (m : ℕ) (a b c : PathModel.{u} m)
    (hab : ¬(a.label = ⊥ ∧ b.label = ⊤)) (hbc : ¬(b.label = ⊥ ∧ c.label = ⊤))
    (hac : ¬(a.label = ⊥ ∧ c.label = ⊤)) :
    eComp SSet.{u} a b c ≫ projectPath m hac =
      (projectPath m hab ⊗ₘ projectPath m hbc) ≫
        eComp SSet.{u} (boundaryObject m a) (boundaryObject m b) (boundaryObject m c) := by
  let I := pathInclusion.{u} m
  let j := I.map (boundaryObject m a) (boundaryObject m c)
  have : Mono j := by
    change Mono (TauCeti.hornHom (⊥ : Vertices.{u} m) _ _).ι
    infer_instance
  apply (cancel_mono j).mp
  rw [Category.assoc, projectPath_ι, (projectionToOrdinal m).map_comp,
    Category.assoc, I.map_comp, ← Category.assoc, tensorHom_comp_tensorHom,
    projectPath_ι, projectPath_ι]
  rfl

private theorem includeBoundary_retract_obj (m : ℕ) (a : pathModel.{u} m) :
    boundaryObject m ((includeBoundary m).obj a) = a := by
  apply congrArg TauCeti.HornThickening.mk
  change collapseLabel m ((prefixOrdinal m).obj ⟨a.as⟩).as = a.as
  rw [show ((prefixOrdinal m).obj ⟨a.as⟩).as = ULift.up a.as.down.castSucc from
    ULift.ext (prefixOrdinal_label m ⟨a.as⟩), collapseLabel_castSucc]

set_option backward.isDefEq.respectTransparency false in
private theorem includeBoundary_projectPath (m : ℕ) (a b : pathModel.{u} m)
    (h : ¬(((includeBoundary m).obj a).label = ⊥ ∧ ((includeBoundary m).obj b).label = ⊤)) :
    (includeBoundary m).map a b ≫ projectPath m h =
      eqToHom (congrArg₂ (fun x y : pathModel.{u} m => x ⟶[SSet.{u}] y)
        (includeBoundary_retract_obj m a).symm (includeBoundary_retract_obj m b).symm) := by
  let J := pathInclusion.{u} m
  let K := includeBoundary.{u} m
  have hret : prefixOrdinal.{u} m ≫ collapseOrdinal m = 𝟙 _ := by
    rw [← cosimplicialThickening.map_comp]
    rw [SimplexCategory.δ_comp_σ_succ' (show Fin.last (m + 2) = (Fin.last (m + 1)).succ by rfl)]
    exact cosimplicialThickening.map_id _
  have hF : K ≫ projectionToOrdinal m = J := by
    rw [← Category.assoc, includeBoundary_comp, Category.assoc, hret, Category.comp_id]
  let a' := boundaryObject m (K.obj a)
  let b' := boundaryObject m (K.obj b)
  let j := J.map a' b'
  have : Mono j := by
    change Mono (TauCeti.hornHom (⊥ : Vertices.{u} m) _ _).ι
    infer_instance
  apply (cancel_mono j).mp
  rw [Category.assoc, projectPath_ι]
  have H := map_eq_of_functor_eq hF a b
  change ((K ≫ projectionToOrdinal m).map a b) ≫ eqToHom _ = J.map a b at H
  have he (x : pathModel.{u} m) :
      (K ≫ projectionToOrdinal m).obj x = J.obj x :=
    congrArg J.obj (includeBoundary_retract_obj m x)
  have mapTransport (a₁ a₂ b₁ b₂ : pathModel.{u} m) (ha : a₁ = a₂) (hb : b₁ = b₂) :
      J.map a₁ b₁ ≫ eqToHom (congrArg₂ (fun x y : _ => J.obj x ⟶[SSet.{u}] J.obj y) ha hb) =
        eqToHom (congrArg₂ (fun x y : pathModel.{u} m => x ⟶[SSet.{u}] y) ha hb) ≫ J.map a₂ b₂ := by
    subst a₂ b₂
    simp
  rw [← mapTransport a a' b b' (includeBoundary_retract_obj m a).symm
    (includeBoundary_retract_obj m b).symm]
  let e := eqToHom (congrArg₂
    (fun x y : cosimplicialThickening.{u}.obj ⦋m + 1⦌ => x ⟶[SSet.{u}] y) (he a) (he b))
  apply (cancel_mono e).mp
  change (K ≫ projectionToOrdinal m).map a b ≫ e = (J.map a b ≫ eqToHom _) ≫ e
  rw [H, Category.assoc]
  simp [e, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem endpointProjectedComp_mem (m : ℕ) {y : Vertex.{u} m}
    (h₀ : ⊥ < y) (h₁ : y < ⊤) :
    Subcomplex.range (endpointComp m y ≫ (projectionToOrdinal m).map ⟨⊥⟩ ⟨⊤⟩) ≤
      TauCeti.hornHom (⊥ : Vertices.{u} m) (boundaryObject m ⟨⊥⟩).as
        (boundaryObject m ⟨⊤⟩).as := by
  rintro q _ ⟨⟨s, t⟩, rfl⟩
  apply projected_mem_of_earlier
  exact extreme_comp_earlier m h₀ h₁ s t

/-- Project an actual first-to-apex composite to the boundary hom from
the first vertex to the penultimate vertex. -/
private def endpointProjectedComp (m : ℕ) {y : Vertex.{u} m} (h₀ : ⊥ < y) (h₁ : y < ⊤) :
    ((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨y⟩) ⊗
      ((⟨y⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩) ⟶
      ((⟨collapseLabel m ⊥⟩ : pathModel.{u} m) ⟶[SSet.{u}] ⟨collapseLabel m ⊤⟩) :=
  Subcomplex.lift _ (endpointProjectedComp_mem m h₀ h₁)

set_option backward.isDefEq.respectTransparency false in
private theorem endpointProjectedComp_eq (m : ℕ) {y : Vertex.{u} m}
    (h₀ : ⊥ < y) (h₁ : y < ⊤) :
    endpointProjectedComp m h₀ h₁ =
      (projectPath m (fun h => h₁.ne h.2) ⊗ₘ projectPath m (fun h => h₀.ne' h.1)) ≫
        eComp SSet.{u} (boundaryObject m ⟨⊥⟩) (boundaryObject m ⟨y⟩)
          (boundaryObject m ⟨⊤⟩) := by
  let I := pathInclusion.{u} m
  let j := I.map (boundaryObject m ⟨⊥⟩) (boundaryObject m ⟨⊤⟩)
  have : Mono j := by
    change Mono (TauCeti.hornHom (⊥ : Vertices.{u} m) _ _).ι
    infer_instance
  apply (cancel_mono j).mp
  have hj : endpointProjectedComp m h₀ h₁ ≫ j = endpointComp m y ≫
      (projectionToOrdinal m).map ⟨⊥⟩ ⟨⊤⟩ := Subcomplex.lift_ι _ _
  rw [hj, (projectionToOrdinal m).map_comp,
    Category.assoc, I.map_comp, ← Category.assoc, tensorHom_comp_tensorHom,
    projectPath_ι, projectPath_ι]
  rfl

private theorem boundaryCylinder_init (m : ℕ) :
    RealizedBooleanCube.boundaryCylinder.{u} m ≤
      (simplicialCubeBoundary m).preimage (RealizedBooleanCube.init m) := by
  intro q s hs
  obtain ⟨i, hi⟩ := (mem_boundaryCylinder m s).mp hs
  change (RealizedBooleanCube.init m).app q s ∈ (simplicialCubeBoundary m).obj q
  simp only [simplicialCubeBoundary, Subfunctor.max_obj, Set.mem_union, Subfunctor.iSup_obj,
    Set.mem_iUnion]
  rcases hi with hi | hi
  · exact Or.inr ⟨i, fun h => hi ((RealizedBooleanCube.init_app_mem s _ i).mp h)⟩
  · exact Or.inl ⟨i, (RealizedBooleanCube.init_app_mem s _ i).mpr hi⟩

/-- Forgetting the last coordinate on the actual earlier-coordinate cylinder lands in
the boundary of the earlier cube. -/
def cylinderInit (m : ℕ) :
    (RealizedBooleanCube.boundaryCylinder m : SSet.{u}) ⟶ (simplicialCubeBoundary m : SSet.{u}) :=
  Subcomplex.lift ((RealizedBooleanCube.boundaryCylinder m).ι ≫ RealizedBooleanCube.init m)
    (by rintro q _ ⟨s, rfl⟩; exact boundaryCylinder_init m q s.prop)

theorem cylinderInit_ι (m : ℕ) :
    cylinderInit.{u} m ≫ (simplicialCubeBoundary m).ι =
      (RealizedBooleanCube.boundaryCylinder m).ι ≫ RealizedBooleanCube.init m :=
  Subcomplex.lift_ι _ _

open LastHornCubeExtension (cylinderProjection)

theorem cylinderInit_realized (m : ℕ) (z : |(RealizedBooleanCube.boundaryCylinder.{u} m : SSet.{u})|) :
    RealizedBooleanCube.boundaryHomeo m (toTop.map (cylinderInit m) z) =
      cylinderProjection m (RealizedBooleanCube.boundaryCylinderHomeo m z) := by
  apply Subtype.ext
  rw [RealizedBooleanCube.boundaryHomeo_apply, ← toTop.map_comp_apply, cylinderInit_ι,
    toTop.map_comp_apply, RealizedBooleanCube.homeo_init]
  exact (congrArg Fin.init (RealizedBooleanCube.boundaryCylinderHomeo_apply m z)).symm

private abbrev collapseEndpointCube (m : ℕ) :
    ((projectionToOrdinal.{u} m).obj ⟨⊥⟩ ⟶[SSet.{u}]
      (projectionToOrdinal m).obj ⟨⊤⟩) ≅ simplicialCube.{u} m :=
  eqToIso (congrArg₂
    (fun x y : Vertices.{u} m => (nerve (SimplicialThickening.Path x y) : SSet.{u}))
    (collapseLabel_bot m) (collapseLabel_top m)) ≪≫ endpointCubeIso m

private theorem pathTransport_mem {m : ℕ} {q : SimplexCategoryᵒᵖ} {a b a' b' : Vertices.{u} m}
    (ha : a = a') (hb : b = b') (s : (nerve (SimplicialThickening.Path a b)).obj q)
    (j : Fin (q.unop.len + 1)) (k : Vertices.{u} m) :
    k ∈ (((eqToHom (congrArg₂
      (fun x y : Vertices.{u} m => (nerve (SimplicialThickening.Path x y) : SSet.{u}))
      ha hb)).app q s).obj j).I ↔ k ∈ (s.obj j).I := by
  subst a' b'
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem projectionToOrdinal_endpoint (m : ℕ) :
    (projectionToOrdinal.{u} m).map ⟨⊥⟩ ⟨⊤⟩ ≫ (collapseEndpointCube m).hom =
      (endpointIso m).hom ≫ (boundaryCylinderWithLowerFace m).ι ≫ RealizedBooleanCube.init m := by
  rw [← Category.assoc (endpointIso m).hom, endpointIso_ι]
  ext q : 3
  funext s
  apply ComposableArrows.ext (fun j => ?_) (by intros; subsingleton)
  ext k
  obtain ⟨i⟩ := k
  change ULift.up i ∈ ((endpointCubeIso m).hom.app q
      ((eqToHom (congrArg₂
        (fun x y : Vertices.{u} m => (nerve (SimplicialThickening.Path x y) : SSet.{u}))
        (collapseLabel_bot m) (collapseLabel_top m))).app q (projectedChain m s))).obj j ↔
    ULift.up i ∈ ((RealizedBooleanCube.init m).app q
      ((endpointCubeIso (m + 1)).hom.app q s.val)).obj j
  rw [endpointCubeIso_app_mem, pathTransport_mem (collapseLabel_bot m) (collapseLabel_top m),
    collapse_mem_earlier m s j _
    (interiorVertex_bounds (ULift.up i)).2, RealizedBooleanCube.init_app_mem, endpointCubeIso_app_mem]
  rfl

private abbrev projectedBoundaryIso (m : ℕ) :
    (boundaryObject.{u} m ⟨⊥⟩ ⟶[SSet.{u}] boundaryObject m ⟨⊤⟩) ≅
      (simplicialCubeBoundary m : SSet.{u}) :=
  eqToIso (congrArg₂ (fun a b : pathModel.{u} m => a ⟶[SSet.{u}] b)
    (congrArg TauCeti.HornThickening.mk (collapseLabel_bot m))
    (congrArg TauCeti.HornThickening.mk (collapseLabel_top m))) ≪≫ endpointBoundaryIso m

set_option backward.isDefEq.respectTransparency false in
private theorem projectedBoundaryIso_ι (m : ℕ) :
    (projectedBoundaryIso.{u} m).hom ≫ (simplicialCubeBoundary m).ι =
      (pathInclusion m).map (boundaryObject m ⟨⊥⟩) (boundaryObject m ⟨⊤⟩) ≫
        (collapseEndpointCube m).hom := by
  simp only [projectedBoundaryIso, collapseEndpointCube, Iso.trans_hom, eqToIso.hom,
    Category.assoc, endpointBoundaryIso_ι]
  have h (a b a' b' : pathModel.{u} m) (ha : a = a') (hb : b = b') :
      eqToHom (congrArg₂ (fun x y : pathModel.{u} m => x ⟶[SSet.{u}] y) ha hb) ≫
          (pathInclusion m).map a' b' =
        (pathInclusion m).map a b ≫ eqToHom
          (congrArg₂ (fun x y : pathModel.{u} m =>
            (pathInclusion m).obj x ⟶[SSet.{u}] (pathInclusion m).obj y) ha hb) := by
    subst a' b'
    simp
  rw [← Category.assoc, h _ _ _ _
    (congrArg TauCeti.HornThickening.mk (collapseLabel_bot m))
    (congrArg TauCeti.HornThickening.mk (collapseLabel_top m)), Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem endpointProjectedComp_chart (m : ℕ) {y : Vertex.{u} m} (h₀ : ⊥ < y) (h₁ : y < ⊤) :
    endpointProjectedComp m h₀ h₁ ≫ (projectedBoundaryIso m).hom =
      endpointCompToCylinder m h₀ h₁ ≫ cylinderInit m := by
  apply (cancel_mono (simplicialCubeBoundary m).ι).mp
  rw [Category.assoc, projectedBoundaryIso_ι, ← Category.assoc,
    show endpointProjectedComp m h₀ h₁ ≫
      (pathInclusion m).map (boundaryObject m ⟨⊥⟩) (boundaryObject m ⟨⊤⟩) = _ from
        Subcomplex.lift_ι _ _, Category.assoc, projectionToOrdinal_endpoint,
    Category.assoc, cylinderInit_ι]
  rw [← Subcomplex.homOfLE_ι (RealizedBooleanCube.boundaryCylinder_le_boundaryCylinderWithLowerFace m)]
  simpa only [Category.assoc] using
    (endpointCompToCylinder_inclusion_assoc m h₀ h₁
      ((boundaryCylinderWithLowerFace m).ι ≫ RealizedBooleanCube.init m)).symm

/-! ## Strict extension on realization -/

open TopologicalCategory
open CategoryTheory.Functor.LaxMonoidal

local notation "R" => cgGeometricRealization
local notation "V" => CompactlyGeneratedWeakHausdorff

private abbrev hornCG (m : ℕ) := cgRealizationEnrichment (PathModel.{u} m)
private abbrev boundaryCG (m : ℕ) := cgRealizationEnrichment (pathModel.{u} m)

private abbrev valueCG {X Y : V} (f : X ⟶ Y) : C(X.obj, Y.obj) :=
  (cgForgetToTop.map f).hom

private theorem hom_ext_CG {X Y : V} {f g : X ⟶ Y} (h : ∀ t, valueCG f t = valueCG g t) : f = g :=
  cgForgetToTopFullyFaithful.map_injective (ConcreteCategory.hom_ext _ _ h)

private theorem map_composePoints {C : TopologicalCategory.{u, v}} {D : TopologicalCategory.{u, w}}
    (F : EnrichedFunctor V C D) {a b c : C} (s : homSpace a b) (t : homSpace b c) :
    valueCG (F.map a c) (composePoints s t) =
      composePoints (valueCG (F.map a b) s) (valueCG (F.map b c) t) :=
  congrArg (fun f => valueCG f (s, t)) (F.map_comp a b c)

private theorem composePoints_post {C : TopologicalCategory.{u, v}} {a b c z : C}
    (s : homSpace a b) (t : homSpace b c) (p : homSpace c z) :
    composePoints (composePoints s t) p = composePoints s (composePoints t p) :=
  congrArg (fun f => valueCG f (s, (t, p))) (e_assoc V a b c z)

private theorem composePoints_id_left {C : TopologicalCategory.{u, v}} {a b : C} (p : homSpace a b) :
    composePoints (identityPoint a) p = p :=
  congrArg (fun f => valueCG f p) (e_id_comp V a b)

private theorem composePoints_id_right {C : TopologicalCategory.{u, v}} {a b : C} (p : homSpace a b) :
    composePoints p (identityPoint b) = p :=
  congrArg (fun f => valueCG f p) (e_comp_id V a b)

private theorem hornHom_order (m : ℕ) {a b : PathModel.{u} m}
    (x : homSpace (C := hornCG m) a b) : a.label ≤ b.label := by
  obtain ⟨_, s, _, _⟩ := exists_realizationPoint x
  exact endpoints_le s.val

set_option backward.isDefEq.respectTransparency false in
private theorem hornHom_id (m : ℕ) (a : PathModel.{u} m) (x : homSpace (C := hornCG m) a a) :
    x = identityPoint (C := hornCG m) a := by
  have hm : IsIso ((inclusion m).map a a) := by
    rw [inclusion_map_eq]
    change IsIso (C := SSet.{u}) (pathHom a.label a.label).ι
    rw [pathHom_eq_top
      (fun h => (bot_lt_penultimate m).ne (h.1.symm.trans h.2))
      (fun h => (bot_lt_top : (⊥ : Vertex.{u} m) < ⊤).ne (h.1.symm.trans h.2)),
      ← Subcomplex.topIso_hom]
    infer_instance
  have hi : IsIso (eId SSet.{u} ((inclusion m).obj a)) :=
    SimplicialThickening.isIso_eId ((inclusion m).obj a)
  have hh : IsIso (eId SSet.{u} a ≫ (inclusion m).map a a) := by
    rw [(inclusion m).map_id]
    infer_instance
  have : IsIso (eId SSet.{u} a) := IsIso.of_isIso_comp_right _ ((inclusion m).map a a)
  have : IsIso (eId V (C := hornCG m) a) := by
    change IsIso (ε R ≫ cgGeometricRealization.map (eId SSet.{u} a))
    infer_instance
  let f := eId V (C := hornCG m) a
  have hf (z : homSpace (C := hornCG m) a a) : valueCG f (valueCG (inv f) z) = z :=
    congrArg (fun k => valueCG k z) (IsIso.inv_hom_id f)
  have hx : valueCG (inv f) x = PUnit.unit := @Subsingleton.elim PUnit _ _ _
  exact (hf x).symm.trans (congrArg (valueCG f) hx)

set_option backward.isDefEq.respectTransparency false in
private theorem realize_path_map_comp (m : ℕ) {a b c : PathModel.{u} m}
    {f : (a ⟶[SSet.{u}] b) ⟶ (boundaryObject m a ⟶[SSet.{u}] boundaryObject m b)}
    {g : (b ⟶[SSet.{u}] c) ⟶ (boundaryObject m b ⟶[SSet.{u}] boundaryObject m c)}
    {k : (a ⟶[SSet.{u}] c) ⟶ (boundaryObject m a ⟶[SSet.{u}] boundaryObject m c)}
    (h : eComp SSet.{u} a b c ≫ k =
      (f ⊗ₘ g) ≫ eComp SSet.{u} (boundaryObject m a) (boundaryObject m b) (boundaryObject m c))
    (s : homSpace (C := hornCG m) a b) (t : homSpace (C := hornCG m) b c) :
    valueCG (cgGeometricRealization.map k) (composePoints s t) =
      composePoints (C := boundaryCG m) (valueCG (cgGeometricRealization.map f) s)
        (valueCG (cgGeometricRealization.map g) t) := by
  have he : eComp V (C := hornCG m) a b c ≫ cgGeometricRealization.map k =
      (cgGeometricRealization.map f ⊗ₘ cgGeometricRealization.map g) ≫ eComp V (C := boundaryCG m)
        (boundaryObject m a) (boundaryObject m b) (boundaryObject m c) := by
    change (μ R _ _ ≫ cgGeometricRealization.map (eComp SSet.{u} a b c)) ≫ cgGeometricRealization.map k =
      (cgGeometricRealization.map f ⊗ₘ cgGeometricRealization.map g) ≫ μ R _ _ ≫
        cgGeometricRealization.map (eComp SSet.{u} _ _ _)
    rw [Category.assoc, ← cgGeometricRealization.map_comp, h, cgGeometricRealization.map_comp, μ_natural_assoc]
  exact congrArg (fun i => valueCG i (s, t)) he

variable {m : ℕ} {C : TopologicalCategory.{u, v}}

private def hornObj (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C)
    (z : C) (a : PathModel.{u} m) : C :=
  if a.label = ⊤ then z else F.obj (boundaryObject m a)

private abbrev penultimatePointType
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C) :=
  homSpace (F.obj (boundaryObject m ⟨⊤⟩)) z

private abbrev endpointMapType
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C) :=
  cgGeometricRealization.obj ((⟨⊥⟩ : PathModel.{u} m) ⟶[SSet.{u}] ⟨⊤⟩) ⟶
    (F.obj (boundaryObject m ⟨⊥⟩) ⟶[V] z)

private abbrev projectedValue
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C)
    {a b : PathModel.{u} m} (h : ¬(a.label = ⊥ ∧ b.label = ⊤))
    (s : homSpace (C := hornCG m) a b) :
    homSpace (F.obj (boundaryObject m a)) (F.obj (boundaryObject m b)) :=
  valueCG (cgGeometricRealization.map (projectPath m h) ≫ F.map (boundaryObject m a) (boundaryObject m b)) s

private theorem hornObj_old
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (a : PathModel.{u} m) (ha : a.label ≠ ⊤) :
    hornObj F z a = F.obj (boundaryObject m a) :=
  ite_eq_right ha

private theorem hornObj_apex
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    : hornObj (m := m) F z ⟨⊤⟩ = z :=
  ite_eq_left rfl

private abbrev cgHomCast {C : TopologicalCategory.{u, v}} {a b a' b' : C}
    (h : a = a') (k : b = b') : (a ⟶[V] b) ⟶ (a' ⟶[V] b') :=
  eqToHom (congrArg₂ (fun x y : C => x ⟶[V] y) h k)

set_option backward.isDefEq.respectTransparency false in
private def hornMap
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z) (a b : PathModel.{u} m) :
    cgGeometricRealization.obj (a ⟶[SSet.{u}] b) ⟶ (hornObj F z a ⟶[V] hornObj F z b) := by
  classical
  by_cases hb : b.label = ⊤
  · obtain ⟨b⟩ := b
    change b = ⊤ at hb
    subst b
    by_cases ha : a.label = ⊤
    · exact cgHom (ContinuousMap.const (homSpace (C := hornCG m) a ⟨⊤⟩) (identityPoint z)) ≫
        cgHomCast (ite_eq_left ha : hornObj F z a = z).symm (hornObj_apex F z).symm
    · by_cases h0 : a.label = ⊥
      · obtain ⟨a⟩ := a
        change a = ⊥ at h0
        subst a
        exact E ≫ cgHomCast (hornObj_old F z ⟨⊥⟩ ha).symm (hornObj_apex F z).symm
      · exact (cgGeometricRealization.map (projectPath m (a := a) (b := ⟨⊤⟩) (fun h => h0 h.1)) ≫
          F.map (boundaryObject m a) (boundaryObject m ⟨⊤⟩) ≫
            cgHom (postcomposeHomSpace (F.obj (boundaryObject m a)) p)) ≫
            cgHomCast (hornObj_old F z a ha).symm (hornObj_apex F z).symm
  · by_cases ha : a.label = ⊤
    · let noPoint (x : homSpace (C := hornCG m) a b) : False :=
        hb (top_le_iff.mp (ha ▸ hornHom_order m x))
      exact cgHom (X := cgGeometricRealization.obj (a ⟶[SSet.{u}] b))
        ⟨fun x => (noPoint x).elim, continuousOn_univ.mp fun x _ => (noPoint x).elim⟩
    · exact (cgGeometricRealization.map (projectPath m (a := a) (b := b) (fun h => hb h.2)) ≫
          F.map (boundaryObject m a) (boundaryObject m b)) ≫
          cgHomCast (hornObj_old F z a ha).symm (hornObj_old F z b hb).symm

open LastHornCubeExtension in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_projected_endpoint {m : ℕ} (h : C.IsFiltered)
    (F : EnrichedFunctor V (boundaryCG.{u} (m + 1)) C) :
    ∃ (z : C) (p : penultimatePointType F z) (E : endpointMapType F z),
      ∀ (y : Vertex.{u} (m + 1)) (h₀ : ⊥ < y) (h₁ : y < ⊤),
        cgGeometricRealization.map (endpointComp (m + 1) y) ≫ E =
          cgGeometricRealization.map (endpointProjectedComp (m + 1) h₀ h₁) ≫
            F.map (boundaryObject (m + 1) ⟨⊥⟩) (boundaryObject (m + 1) ⟨⊤⟩) ≫
            cgHom (postcomposeHomSpace (F.obj (boundaryObject (m + 1) ⟨⊥⟩)) p) := by
  let d := m + 1
  let a := boundaryObject.{u} d ⟨⊥⟩
  let b := boundaryObject.{u} d ⟨⊤⟩
  let J := projectedBoundaryIso.{u} d
  let j := TopCat.homeoOfIso (toTop.mapIso J)
  let e := j.trans (RealizedBooleanCube.boundaryHomeo d)
  let f := (valueCG (F.map a b)).comp (ContinuousMap.ofClass e.symm)
  obtain ⟨z, p, G, hG⟩ := exists_lastHornCylinderExtension h m f
  let E : endpointMapType F z := cgHom (G.comp (toTop.map (endpointIso.{u} d).hom).hom)
  refine ⟨z, p, E, fun y h₀ h₁ => ?_⟩
  apply hom_ext_CG
  intro t
  let s := toTop.map (endpointCompToCylinder d h₀ h₁) t
  have hs : realizedCylinderInclusion d s =
      toTop.map (endpointIso d).hom (toTop.map (endpointComp d y) t) := by
    change toTop.map (Subcomplex.homOfLE _) (toTop.map (endpointCompToCylinder d h₀ h₁) t) = _
    rw [← toTop.map_comp_apply, endpointCompToCylinder_inclusion, toTop.map_comp_apply]
  have ht : e (toTop.map (endpointProjectedComp d h₀ h₁) t) =
      cylinderProjection d (RealizedBooleanCube.boundaryCylinderHomeo d s) := by
    change RealizedBooleanCube.boundaryHomeo d (toTop.map J.hom
      (toTop.map (endpointProjectedComp d h₀ h₁) t)) = _
    rw [← toTop.map_comp_apply, endpointProjectedComp_chart, toTop.map_comp_apply]
    exact cylinderInit_realized d s
  change G (toTop.map (endpointIso d).hom (toTop.map (endpointComp d y) t)) =
    postcomposeHomSpace (F.obj a) p
      (valueCG (F.map a b) (toTop.map (endpointProjectedComp d h₀ h₁) t))
  rw [← hs]
  have hval := DFunLike.congr_fun hG s
  change G (realizedCylinderInclusion d s) =
    postcomposeHomSpace (F.obj a) p
      (valueCG (F.map a b) (e.symm (cylinderProjection d
        (RealizedBooleanCube.boundaryCylinderHomeo d s)))) at hval
  rw [← ht, e.symm_apply_apply] at hval
  exact hval

private def castPoint {C : TopologicalCategory.{u, v}} {a b a' b' : C}
    (h : a = a') (k : b = b') (s : homSpace a b) : homSpace a' b' :=
  valueCG (eqToHom (congrArg₂ (fun x y : C => x ⟶[V] y) h k)) s

private theorem castPoint_injective {C : TopologicalCategory.{u, v}} {a b a' b' : C}
    (h : a = a') (k : b = b') : Function.Injective (castPoint h k) := by
  subst a' b'
  exact fun _ _ e => e

private theorem castPoint_id {C : TopologicalCategory.{u, v}} {a a' : C} (h : a = a') :
    castPoint h h (identityPoint a) = identityPoint a' := by
  subst a'
  rfl

private theorem castPoint_comp {C : TopologicalCategory.{u, v}} {a b c a' b' c' : C}
    (h : a = a') (k : b = b') (l : c = c') (s : homSpace a b) (t : homSpace b c) :
    castPoint h l (composePoints s t) = composePoints (castPoint h k s) (castPoint k l t) := by
  subst a' b' c'
  rfl

@[simp] private theorem castPoint_cancel {C : TopologicalCategory.{u, v}}
    {a b a' b' : C} {X : V} (h : a = a') (k : b = b') (f : X ⟶ (a' ⟶[V] b')) (s : X.obj) :
    castPoint h k (valueCG (f ≫ cgHomCast h.symm k.symm) s) = valueCG f s := by
  subst a' b'
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem hornMap_old
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (a b : PathModel.{u} m) (ha : a.label ≠ ⊤) (hb : b.label ≠ ⊤)
    (s : homSpace (C := hornCG m) a b) :
    castPoint (hornObj_old F z a ha) (hornObj_old F z b hb) (valueCG (hornMap F z p E a b) s) =
      projectedValue F (fun h => hb h.2) s := by
  simp only [hornMap, dite_eq_right ha, dite_eq_right hb, castPoint_cancel]

set_option backward.isDefEq.respectTransparency false in
private theorem hornMap_new
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (a : PathModel.{u} m) (ha : a.label ≠ ⊤) (h0 : a.label ≠ ⊥)
    (s : homSpace (C := hornCG m) a ⟨⊤⟩) :
    castPoint (hornObj_old F z a ha) (hornObj_apex F z) (valueCG (hornMap F z p E a ⟨⊤⟩) s) =
      composePoints (projectedValue F (fun h => h0 h.1) s) p := by
  simp only [hornMap, dite_true, id_eq, dite_eq_right ha, dite_eq_right h0, castPoint_cancel]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem hornMap_endpoint
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (s : homSpace (C := hornCG.{u} m) ⟨⊥⟩ ⟨⊤⟩) :
    castPoint (hornObj_old F z ⟨⊥⟩ bot_ne_top) (hornObj_apex F z)
      (valueCG (hornMap F z p E ⟨⊥⟩ ⟨⊤⟩) s) = valueCG E s := by
  simp only [hornMap, dite_true, id_eq, dite_eq_right (bot_ne_top : (⊥ : Vertex.{u} m) ≠ ⊤),
    castPoint_cancel]

set_option backward.isDefEq.respectTransparency false in
private theorem hornMap_apex
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (s : homSpace (C := hornCG.{u} m) ⟨⊤⟩ ⟨⊤⟩) :
    castPoint (hornObj_apex F z) (hornObj_apex F z)
      (valueCG (hornMap F z p E ⟨⊤⟩ ⟨⊤⟩) s) = identityPoint z := by
  simp only [hornMap, dite_true, id_eq, castPoint_cancel]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem hornMap_id
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (a : PathModel.{u} m) :
    valueCG (hornMap F z p E a a) (identityPoint (C := hornCG m) a) =
      identityPoint (hornObj F z a) := by
  by_cases ha : a.label = ⊤
  · obtain ⟨a⟩ := a
    change a = ⊤ at ha
    subst a
    apply castPoint_injective (hornObj_apex F z) (hornObj_apex F z)
    rw [hornMap_apex, castPoint_id]
  · apply castPoint_injective (hornObj_old F z a ha) (hornObj_old F z a ha)
    rw [hornMap_old F z p E a a ha ha, castPoint_id]
    let b := boundaryObject m a
    have hid : eId V (C := hornCG m) a ≫ (cgGeometricRealization.map (projectPath m (fun h => ha h.2)) ≫ F.map b b) =
        eId V (F.obj b) := by
      change (ε R ≫ cgGeometricRealization.map (eId SSet.{u} a)) ≫
        (cgGeometricRealization.map (projectPath m _) ≫ F.map b b) = _
      rw [Category.assoc, ← Category.assoc (cgGeometricRealization.map _) (cgGeometricRealization.map _),
        ← cgGeometricRealization.map_comp, projectPath_id, ← Category.assoc]
      exact F.map_id b
    exact congrArg (fun k => valueCG k PUnit.unit) hid

private abbrev EndpointComposition (F : EnrichedFunctor V (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z) :=
    ∀ (y : Vertex.{u} m) (h₀ : ⊥ < y) (h₁ : y < ⊤),
      cgGeometricRealization.map (endpointComp m y) ≫ E =
        cgGeometricRealization.map (endpointProjectedComp m h₀ h₁) ≫
          F.map (boundaryObject m ⟨⊥⟩) (boundaryObject m ⟨⊤⟩) ≫
          cgHom (postcomposeHomSpace (F.obj (boundaryObject m ⟨⊥⟩)) p)

set_option backward.isDefEq.respectTransparency false in
private theorem projectedValue_comp
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (a b c : PathModel.{u} m)
    (hab : ¬(a.label = ⊥ ∧ b.label = ⊤)) (hbc : ¬(b.label = ⊥ ∧ c.label = ⊤))
    (hac : ¬(a.label = ⊥ ∧ c.label = ⊤))
    (s : homSpace (C := hornCG m) a b) (t : homSpace (C := hornCG m) b c) :
    projectedValue F hac (composePoints s t) =
      composePoints (projectedValue F hab s) (projectedValue F hbc t) := by
  change valueCG (F.map _ _) (valueCG (cgGeometricRealization.map _) (composePoints s t)) = _
  rw [realize_path_map_comp m (projectPath_comp m a b c hab hbc hac), map_composePoints]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endpointValue_comp
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (hE : EndpointComposition F z p E) (y : Vertex.{u} m) (h₀ : ⊥ < y) (h₁ : y < ⊤)
    (s : homSpace (C := hornCG m) ⟨⊥⟩ ⟨y⟩) (t : homSpace (C := hornCG m) ⟨y⟩ ⟨⊤⟩) :
    valueCG E (composePoints s t) =
      composePoints (projectedValue F (fun h => h₁.ne h.2) s)
        (composePoints (projectedValue F (fun h => h₀.ne' h.1) t) p) := by
  let f := projectPath m (a := ⟨⊥⟩) (b := ⟨y⟩) (fun h => h₁.ne h.2)
  let g := projectPath m (a := ⟨y⟩) (b := ⟨⊤⟩) (fun h => h₀.ne' h.1)
  let c := eComp SSet.{u} (boundaryObject m ⟨⊥⟩) (boundaryObject m ⟨y⟩) (boundaryObject m ⟨⊤⟩)
  have hμ : μ R _ _ ≫ cgGeometricRealization.map (endpointProjectedComp m h₀ h₁) =
      (cgGeometricRealization.map f ⊗ₘ cgGeometricRealization.map g) ≫ μ R _ _ ≫
        cgGeometricRealization.map c := by
    rw [endpointProjectedComp_eq, cgGeometricRealization.map_comp, μ_natural_assoc]
  have hv := congrArg (fun k => valueCG (μ R _ _ ≫ k) (s, t)) (hE y h₀ h₁)
  simp only [← Category.assoc] at hv
  rw [hμ] at hv
  change valueCG E (composePoints s t) =
    postcomposeHomSpace _ p (valueCG (F.map _ _)
      (composePoints (C := boundaryCG m) (valueCG (cgGeometricRealization.map f) s)
        (valueCG (cgGeometricRealization.map g) t))) at hv
  rw [hv, map_composePoints, postcomposeHomSpace_apply, composePoints_post]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem hornMap_comp
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (hE : EndpointComposition F z p E) (a b c : PathModel.{u} m)
    (s : homSpace (C := hornCG m) a b) (t : homSpace (C := hornCG m) b c) :
    valueCG (hornMap F z p E a c) (composePoints s t) =
      composePoints (valueCG (hornMap F z p E a b) s) (valueCG (hornMap F z p E b c) t) := by
  have hab := hornHom_order m s
  have hbc := hornHom_order m t
  by_cases eab : a = b
  · subst b
    rw [hornHom_id m a s, composePoints_id_left, hornMap_id, composePoints_id_left]
  by_cases ebc : b = c
  · subst c
    rw [hornHom_id m b t, composePoints_id_right, hornMap_id, composePoints_id_right]
  have hab' : a.label < b.label := hab.lt_of_ne (fun e => eab (congrArg PathModel.mk e))
  have hbc' : b.label < c.label := hbc.lt_of_ne (fun e => ebc (congrArg PathModel.mk e))
  have ha : a.label ≠ ⊤ := (hab'.trans_le le_top).ne
  have hb : b.label ≠ ⊤ := (hbc'.trans_le le_top).ne
  by_cases hc : c.label = ⊤
  · obtain ⟨c⟩ := c
    change c = ⊤ at hc
    subst c
    have hb₀ : ⊥ < b.label := bot_le.trans_lt hab'
    apply castPoint_injective (hornObj_old F z a ha) (hornObj_apex F z)
    rw [castPoint_comp _ (hornObj_old F z b hb), hornMap_old F z p E a b ha hb,
      hornMap_new F z p E b hb hb₀.ne']
    by_cases ha₀ : a.label = ⊥
    · obtain ⟨a⟩ := a
      change a = ⊥ at ha₀
      subst a
      rw [hornMap_endpoint]
      exact endpointValue_comp F z p E hE b.label hb₀ hbc' s t
    · rw [hornMap_new F z p E a ha ha₀, projectedValue_comp F a b ⟨⊤⟩
        (fun h => hb h.2) (fun h => hb₀.ne' h.1) (fun h => ha₀ h.1),
        composePoints_post]
  · apply castPoint_injective (hornObj_old F z a ha) (hornObj_old F z c hc)
    rw [castPoint_comp _ (hornObj_old F z b hb), hornMap_old F z p E a c ha hc,
      hornMap_old F z p E a b ha hb, hornMap_old F z p E b c hb hc]
    exact projectedValue_comp F a b c
      (fun h => hb h.2) (fun h => hc h.2) (fun h => hc h.2) s t

private theorem includeBoundary_label_ne_top (m : ℕ) (a : pathModel.{u} m) :
    ((includeBoundary m).obj a).label ≠ ⊤ := by
  intro h
  exact (Fin.castSucc_lt_last a.as.down).ne
    ((prefixOrdinal_label m ⟨a.as⟩).symm.trans (congrArg ULift.down h))

set_option backward.isDefEq.respectTransparency false in
private def hornExtension
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u} (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z)
    (hE : EndpointComposition F z p E) :
    EnrichedFunctor V (hornCG.{u} m) C where
  obj := hornObj F z
  map := hornMap F z p E
  map_id a := hom_ext_CG fun t => by
    have ht : t = PUnit.unit := @Subsingleton.elim PUnit _ _ _
    subst t
    exact hornMap_id F z p E a
  map_comp a b c := hom_ext_CG fun (s, t) => hornMap_comp F z p E hE a b c s t

set_option backward.isDefEq.respectTransparency false in
private theorem hornExtension_restrict {C : TopologicalCategory.{u, u}}
    (F : EnrichedFunctor V (boundaryCG.{u} m) C) (z : C)
    (p : penultimatePointType F z) (E : endpointMapType F z) (hE : EndpointComposition F z p E) :
    cgRealizationEnrichmentFunctor.map (includeBoundary m) ≫ hornExtension F z p E hE = F := by
  let I := includeBoundary.{u} m
  let h (a : pathModel.{u} m) := includeBoundary_label_ne_top m a
  let e (a : pathModel.{u} m) := hornObj_old F z (I.obj a) (h a)
  let k (a : pathModel.{u} m) := includeBoundary_retract_obj m a
  refine EnrichedFunctor.ext V (fun a => (e a).trans (congrArg F.obj (k a))) ?_
  intro a b
  apply hom_ext_CG
  intro s
  have hs := hornMap_old F z p E (I.obj a) (I.obj b) (h a) (h b)
    (valueCG (cgGeometricRealization.map (I.map a b)) s)
  have hp :
      projectedValue F (fun hh => h b hh.2) (valueCG (cgGeometricRealization.map (I.map a b)) s) =
        valueCG (F.map (boundaryObject m (I.obj a)) (boundaryObject m (I.obj b)))
          (valueCG (eqToHom (congrArg₂ (fun x y : boundaryCG.{u} m => (x ⟶[V] y))
            (k a).symm (k b).symm)) s) := by
    have hm : cgGeometricRealization.map (I.map a b) ≫
        cgGeometricRealization.map (projectPath m (fun hh => h b hh.2)) =
          eqToHom (congrArg₂ (fun x y : boundaryCG.{u} m => x ⟶[V] y)
            (k a).symm (k b).symm) := by
      rw [← cgGeometricRealization.map_comp, includeBoundary_projectPath, eqToHom_map]
    exact congrArg (fun f => valueCG (f ≫ F.map _ _) s) hm
  have hf (a₁ a₂ b₁ b₂ : pathModel.{u} m) (ha : a₁ = a₂) (hb : b₁ = b₂)
      (s : homSpace (C := boundaryCG m) a₂ b₂) :
      castPoint (congrArg F.obj ha) (congrArg F.obj hb)
        (valueCG (F.map a₁ b₁) (valueCG
          (eqToHom (congrArg₂ (fun x y : boundaryCG.{u} m => x ⟶[V] y) ha.symm hb.symm)) s)) =
        valueCG (F.map a₂ b₂) s := by
    subst a₁ b₁
    rfl
  have ht {x x' x'' y y' y'' : C} (hx : x = x') (hy : y = y')
      (hx' : x' = x'') (hy' : y' = y'') (t : homSpace x y) :
      castPoint (hx.trans hx') (hy.trans hy') t = castPoint hx' hy' (castPoint hx hy t) := by
    subst x' y' x'' y''
    rfl
  change castPoint ((e a).trans (congrArg F.obj (k a))) ((e b).trans (congrArg F.obj (k b)))
    (valueCG (hornMap F z p E (I.obj a) (I.obj b))
      (valueCG (cgGeometricRealization.map (I.map a b)) s)) = _
  rw [ht (e a) (e b) (congrArg F.obj (k a)) (congrArg F.obj (k b)), hs, hp]
  exact hf _ _ _ _ (k a) (k b) s

set_option backward.isDefEq.respectTransparency false in
/-- The filteredness clauses extend an enriched boundary diagram across the realized last-horn
path model. The new endpoint map is restricted to the earlier-coordinate cylinder on every
genuine composite. -/
theorem exists_realized_extension {C : TopologicalCategory.{u, u}} (hC : C.IsFiltered) (m : ℕ)
    (F : cgRealizationEnrichmentFunctor.obj (CoherentBoundary.pathModel.{u} (m + 1)) ⟶ C) :
    ∃ G : cgRealizationEnrichmentFunctor.obj
        (EnrichedCat.of SSet.{u} (PathModel.{u} (m + 1))) ⟶ C,
      cgRealizationEnrichmentFunctor.map (includeBoundary (m + 1)) ≫ G = F := by
  obtain ⟨z, p, E, hE⟩ := exists_projected_endpoint hC F
  exact ⟨hornExtension F z p E hE, hornExtension_restrict F z p E hE⟩

end

end HigherToposTheory.LastHornPathCategory

namespace HigherToposTheory.TopologicalCategory

open RealizedCoherentBoundary
open LeanFormalizations.Quasicategories (boundaryToLastHorn)
open LastHornCubeExtension
open RealizedBooleanCube (boundaryCylinderWithLowerFace)

noncomputable section

/-- The actual endpoint Hom map of a topological coherent boundary, in
cube boundary coordinates. -/
def coherentBoundaryEndpointMap {C : TopologicalCategory.{u, v}} (d : ℕ)
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (topologicalCoherentRealization.obj (∂Δ[d + 1] : SSet.{u})) C) :
    C(Cube.boundary (Fin d), homSpace (F.obj (boundaryVertex d 0))
      (F.obj (boundaryVertex d (Fin.last (d + 1))))) :=
  (cgForgetToTop.map (F.map (boundaryVertex d 0) (boundaryVertex d (Fin.last (d + 1))))).hom.comp
    (ContinuousMap.ofClass (boundaryHomeo d).symm)

/-- The sphere clause supplies the endpoint map for the converse of HTT
Proposition 5.3.1.15. For a boundary of a simplex of dimension `n+2`, its
endpoint hom is the boundary of the `(n+1)`-cube, so the sphere is `Sⁿ`.
The resulting continuous map covers the earlier-coordinate boundary cylinder
and the face where the penultimate vertex has coordinate zero. -/
theorem IsFiltered.exists_lastHornEndpointExtension {C : TopologicalCategory.{u, v}}
    (h : C.IsFiltered) (n : ℕ)
    (F : EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      (topologicalCoherentRealization.obj (∂Δ[n + 2] : SSet.{u})) C) :
    let x := F.obj (boundaryVertex (n + 1) 0)
    let y := F.obj (boundaryVertex (n + 1) (Fin.last (n + 2)))
    ∃ (z : C) (p : homSpace y z)
      (G : C(|(boundaryCylinderWithLowerFace.{u} (n + 1) : SSet.{u})|, homSpace x z)),
      G.comp (realizedCylinderInclusion (n + 1)) =
        realizedBoundaryMap (n + 1) ((postcomposeHomSpace x p).comp
          (coherentBoundaryEndpointMap (n + 1) F)) :=
  exists_lastHornCylinderExtension h n (coherentBoundaryEndpointMap (n + 1) F)

set_option backward.isDefEq.respectTransparency false in
/-- For the converse of HTT Proposition 5.3.1.15, it suffices to extend
topological functors from the realized boundary path category to the realized
last-horn path category in dimensions at least two. The two smaller horns use
the common-target clause. -/
theorem IsFiltered.topologicalNerve_of_extend_boundaryPathModel
    {C : TopologicalCategory.{u, u}} (h : C.IsFiltered)
    (extend : ∀ (m : ℕ)
      (F : cgRealizationEnrichmentFunctor.obj (CoherentBoundary.pathModel.{u} (m + 1)) ⟶ C),
      ∃ G : cgRealizationEnrichmentFunctor.obj
          (EnrichedCat.of SSet.{u} (LastHornPathCategory.PathModel.{u} (m + 1))) ⟶ C,
        cgRealizationEnrichmentFunctor.map (LastHornPathCategory.includeBoundary (m + 1)) ≫ G = F) :
    HigherToposTheory.IsFiltered (topologicalNerve C) := by
  let := topologicalNerve_quasicategory C
  apply isFiltered_of_extend_boundaryToLastHorn
  intro n f
  cases n with
  | zero => exact extend_boundaryToLastHorn_zero h.nonempty f
  | succ n =>
    cases n with
    | zero =>
      refine extend_boundaryToLastHorn_one (fun x y => ?_) f
      obtain ⟨z, hz⟩ := h.1 2 (Fin.cases x (fun _ => y))
      exact ⟨z, hz 0, hz 1⟩
    | succ n =>
      let m := n + 1
      let R := coherentRealization.{u}
      let T := cgRealizationEnrichmentFunctor.{u}
      let adj := topologicalCoherentRealizationAdjunction.{u}
      let e := T.mapIso (coherentBoundaryModelIso.{u} m)
      let F := (adj.homEquiv _ C).symm f
      obtain ⟨G, hG⟩ := extend n (e.inv ≫ F)
      let E := T.map (LastHornCoherentPathLifts.toPathModel m) ≫ G
      refine ⟨(adj.homEquiv _ C) E, ?_⟩
      rw [← adj.homEquiv_naturality_left]
      have hr : topologicalCoherentRealization.map (boundaryToLastHorn (m + 1)) ≫ E = F := by
        change T.map (R.map (boundaryToLastHorn (m + 1))) ≫ (T.map _ ≫ G) = F
        rw [← T.map_comp_assoc, LastHornPathCategory.boundaryToLastHorn_toPathModel,
          T.map_comp, Category.assoc, hG]
        exact e.hom_inv_id_assoc _
      exact (congrArg (adj.homEquiv _ C) hr).trans (Equiv.apply_symm_apply _ _)

/-- A filtered topological category has a filtered coherent nerve when its objects and
mapping spaces are in the same universe. -/
theorem IsFiltered.topologicalNerve_sameUniverse {C : TopologicalCategory.{u, u}} (h : C.IsFiltered) :
    HigherToposTheory.IsFiltered (HigherToposTheory.topologicalNerve C) :=
  h.topologicalNerve_of_extend_boundaryPathModel
    (LastHornPathCategory.exists_realized_extension h)


end

end HigherToposTheory.TopologicalCategory
