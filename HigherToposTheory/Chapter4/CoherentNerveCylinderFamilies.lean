module

public import HigherToposTheory.Chapter4.PointedYonedaTriangles
public import HigherToposTheory.Chapter4.CoherentRealizationProducts
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Cylinders from enriched Homs of coherent nerves

The mate of the Q-realization projection gives a family of arrows
parameterized by each enriched Hom. The cylinder family is natural under
enriched functors and respects binary products.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

local notation "N" => simplicialNerveFunctor
local notation "vtx" => coherentNerveVertexEquiv
local notation "Q" => rightMappingSingular coherentRealizationObjectsIso
local notation "q" => projectionMate coherentRightMappingAdjunction coherentRightMappingProjection

private theorem rightCylinder_naturality {C D : SSet.{u}} (f : C ⟶ D) (x y : C _⦋0⦌) :
    rightMappingSpaceCylinderInclusion x y ≫ cylinderMappingFiberMap f x y =
      rightMappingSpaceMap f x y ≫ rightMappingSpaceCylinderInclusion
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  rw [rightMappingSpaceCylinderInclusion, Category.assoc, rightMappingSpaceToCylinderFiber_naturality,
    ← Category.assoc, ← rightMappingSpaceIso_naturality, Category.assoc,
    rightMappingSpaceCylinderInclusion]

private theorem rawIso_transport {C : SmallSimplicialCategory.{u}} {x y x' y' : ((N).obj C) _⦋0⦌}
    (hx : x = x') (hy : y = y') :
    (eqToHom (by rw [hx, hy]) : rightMappingSpace x y ⟶ rightMappingSpace x' y') ≫
        (coherentNerveRightMappingIso x' y').hom =
      (coherentNerveRightMappingIso x y).hom ≫ (Q).map
        (eqToHom (by rw [hx, hy]) :
          ((vtx C) x ⟶[SSet.{u}] (vtx C) y) ⟶ ((vtx C) x' ⟶[SSet.{u}] (vtx C) y')) := by
  subst x' y'
  simp

private theorem homMap_transport {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    {x y X Y : C} (hx : x = X) (hy : y = Y) {a b : D}
    (ha : F.obj x = a) (hb : F.obj y = b) :
    homMap F ha hb ≫ (eqToHom (by rw [← ha, ← hb, hx, hy]) :
      (a ⟶[SSet.{u}] b) ⟶ (F.obj X ⟶[SSet.{u}] F.obj Y)) =
    (eqToHom (by rw [hx, hy]) : (x ⟶[SSet.{u}] y) ⟶ (X ⟶[SSet.{u}] Y)) ≫ F.map X Y := by
  subst X Y a b
  simp [homMap]

/-- A nerve map takes the vertex of an object to the vertex of its image. -/
theorem nerveMap_vertex_of_object {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (X : C) :
    ((N).map F).app (op ⦋0⦌) ((vtx C).symm X) = (vtx D).symm (F.obj X) := by
  apply (vtx D).eq_symm_apply.mpr
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]

private def namedRightMap {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (X Y : C) :
    rightMappingSpace ((vtx C).symm X) ((vtx C).symm Y) ⟶
      rightMappingSpace ((vtx D).symm (F.obj X)) ((vtx D).symm (F.obj Y)) :=
  rightMappingSpaceMap ((N).map F) _ _ ≫
    eqToHom (by rw [nerveMap_vertex_of_object F X, nerveMap_vertex_of_object F Y])

set_option backward.isDefEq.respectTransparency false in
private theorem namedIso_naturality {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (X Y : C) :
    namedRightMap F X Y ≫ (coherentNerveRightMappingIsoOfObjects (F.obj X) (F.obj Y)).hom =
      (coherentNerveRightMappingIsoOfObjects X Y).hom ≫ (Q).map (F.map X Y) := by
  let x := (vtx C).symm X
  let y := (vtx C).symm Y
  let x' := ((N).map F).app (op ⦋0⦌) x
  let y' := ((N).map F).app (op ⦋0⦌) y
  let z := (vtx D).symm (F.obj X)
  let w := (vtx D).symm (F.obj Y)
  have hx : x' = z := nerveMap_vertex_of_object F X
  have hy : y' = w := nerveMap_vertex_of_object F Y
  have hvx : (vtx C) x = X := Equiv.apply_symm_apply _ _
  have hvy : (vtx C) y = Y := Equiv.apply_symm_apply _ _
  have htx : F.obj ((vtx C) x) = (vtx D) x' := (coherentNerveVertexEquiv_naturality F x).symm
  have hty : F.obj ((vtx C) y) = (vtx D) y' := (coherentNerveVertexEquiv_naturality F y).symm
  unfold namedRightMap coherentNerveRightMappingIsoOfObjects
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc (eqToHom _), rawIso_transport hx hy,
    Category.assoc, ← Category.assoc (rightMappingSpaceMap _ _ _), coherentNerveRightMappingIso_naturality]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp]
  congr 1
  apply congrArg (Q).map
  simp only [eqToIso.hom]
  have ht : (eqToHom (by rw [hx, hy]) :
      ((vtx D) x' ⟶[SSet.{u}] (vtx D) y') ⟶ ((vtx D) z ⟶[SSet.{u}] (vtx D) w)) ≫
      (eqToHom (by simp [z, w]) :
        ((vtx D) z ⟶[SSet.{u}] (vtx D) w) ⟶ (F.obj X ⟶[SSet.{u}] F.obj Y)) =
    eqToHom (by rw [hx, hy]; simp [z, w]) := eqToHom_trans _ _
  rw [ht]
  exact homMap_transport F hvx hvy htx hty

/-- The canonical map from the enriched Hom to the right mapping space
uses the mate of the Q-realization projection. -/
@[expose] def coherentHomToRightMapping {C : SmallSimplicialCategory.{u}} (X Y : C) :
    (X ⟶[SSet.{u}] Y) ⟶ rightMappingSpace ((vtx C).symm X) ((vtx C).symm Y) :=
  (q).app _ ≫ (coherentNerveRightMappingIsoOfObjects X Y).inv

private theorem coherentHomToRightMapping_naturality {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (X Y : C) :
    coherentHomToRightMapping X Y ≫ namedRightMap F X Y =
      F.map X Y ≫ coherentHomToRightMapping (F.obj X) (F.obj Y) := by
  apply (cancel_mono (coherentNerveRightMappingIsoOfObjects (F.obj X) (F.obj Y)).hom).1
  simp only [coherentHomToRightMapping, Category.assoc, namedIso_naturality, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact ((q).naturality (F.map X Y)).symm

/-- The cylinder obtained from the canonical comparison with the actual
right mapping space. Its parameter is the enriched Hom. -/
@[expose] def coherentHomCylinder {C : SmallSimplicialCategory.{u}} (X Y : C) :
    (X ⟶[SSet.{u}] Y) ⊗ Δ[1] ⟶ (N).obj C :=
  cylinderFamilyPrism (coherentHomToRightMapping X Y ≫ rightMappingSpaceCylinderInclusion _ _)

/-- Changing the parameter of a cylinder family precomposes its prism. -/
theorem cylinderFamilyPrism_precomp {B T S : SSet.{u}} {x y : S _⦋0⦌}
    (a : B ⟶ T) (f : T ⟶ cylinderMappingFiber x y) :
    cylinderFamilyPrism (a ≫ f) = (a ▷ Δ[1]) ≫ cylinderFamilyPrism f := by
  rw [cylinderFamilyPrism, cylinderFamilyPrism, cylinderMappingFiberHomEquiv_naturality,
    ← BraidedCategory.braiding_naturality_left_assoc]

private theorem familyPrism_postcomp {B S T : SSet.{u}} {x y : S _⦋0⦌}
    (a : B ⟶ cylinderMappingFiber x y) (f : S ⟶ T) :
    cylinderFamilyPrism (a ≫ cylinderMappingFiberMap f x y) =
      cylinderFamilyPrism a ≫ f := by
  rw [cylinderFamilyPrism, cylinderFamilyPrism, cylinderMappingFiberMap_homEquiv, Category.assoc]

private theorem cylinderInclusion_transport {S : SSet.{u}} {x y x' y' : S _⦋0⦌}
    (hx : x = x') (hy : y = y') :
    (eqToHom (by rw [hx, hy]) : rightMappingSpace x y ⟶ rightMappingSpace x' y') ≫
        rightMappingSpaceCylinderInclusion x' y' =
      rightMappingSpaceCylinderInclusion x y ≫
        (eqToHom (by rw [hx, hy]) : cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y') := by
  subst x' y'
  simp

private theorem cylinderPrism_transport {B S : SSet.{u}} {x y x' y' : S _⦋0⦌}
    (hx : x = x') (hy : y = y') (a : B ⟶ cylinderMappingFiber x y) :
    cylinderFamilyPrism
      (a ≫ (eqToHom (by rw [hx, hy]) : cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y')) =
        cylinderFamilyPrism a := by
  subst x' y'
  simp

/-- Changing the ambient simplicial set postcomposes the corresponding
cylinder family, with the images of its endpoints specified. -/
theorem cylinderFamilyPrism_rightMappingMapTo {B S T : SSet.{u}} {x y : S _⦋0⦌}
    (b : B ⟶ rightMappingSpace x y) (f : S ⟶ T) {x' y' : T _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    cylinderFamilyPrism (b ≫ rightMappingSpaceMap f x y ≫
      eqToHom (by rw [hx, hy]) ≫ rightMappingSpaceCylinderInclusion x' y') =
    cylinderFamilyPrism (b ≫ rightMappingSpaceCylinderInclusion x y) ≫ f := by
  subst x' y'
  rw [eqToHom_refl, Category.id_comp, ← rightCylinder_naturality,
    ← Category.assoc, familyPrism_postcomp]

/-- Applying an enriched functor to the cylinder acts on its parameter by
the map on the specified enriched Hom. -/
theorem coherentHomCylinder_naturality {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (X Y : C) :
    (F.map X Y ▷ Δ[1]) ≫ coherentHomCylinder (F.obj X) (F.obj Y) =
      coherentHomCylinder X Y ≫ (N).map F := by
  rw [coherentHomCylinder, coherentHomCylinder, ← cylinderFamilyPrism_precomp, ← Category.assoc,
    ← coherentHomToRightMapping_naturality, Category.assoc, namedRightMap, Category.assoc,
    cylinderInclusion_transport (nerveMap_vertex_of_object F X) (nerveMap_vertex_of_object F Y)]
  simp only [← Category.assoc _ _ (eqToHom _)]
  rw [cylinderPrism_transport (nerveMap_vertex_of_object F X) (nerveMap_vertex_of_object F Y)]
  rw [← familyPrism_postcomp, Category.assoc, rightCylinder_naturality]

/-- Naturality of the canonical cylinder with the image objects specified. -/
theorem coherentHomCylinder_naturalityTo {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (X Y : C) {A B : D} (hA : F.obj X = A) (hB : F.obj Y = B) :
    (homMap F hA hB ▷ Δ[1]) ≫ coherentHomCylinder A B =
      coherentHomCylinder X Y ≫ (N).map F := by
  subst A B
  rw [homMap, eqToHom_refl, Category.comp_id, coherentHomCylinder_naturality]

/-- The initial end of the canonical cylinder is the source object. -/
theorem coherentHomCylinder_zero {C : SmallSimplicialCategory.{u}} (X Y : C) :
    SSet.ι₀ ≫ coherentHomCylinder X Y = SSet.const ((vtx C).symm X) :=
  cylinderFamilyPrism_zero _

/-- The final end of the canonical cylinder is the target object. -/
theorem coherentHomCylinder_one {C : SmallSimplicialCategory.{u}} (X Y : C) :
    SSet.ι₁ ≫ coherentHomCylinder X Y = SSet.const ((vtx C).symm Y) :=
  cylinderFamilyPrism_one _

private def unitCategory : SmallSimplicialCategory.{u} :=
  letI : EnrichedCategory SSet.{u} PUnit.{u + 1} :=
    { Hom _ _ := 𝟙_ SSet.{u}
      id _ := 𝟙 _
      comp _ _ _ := toUnit _
      id_comp _ _ := toUnit_unique _ _
      comp_id _ _ := toUnit_unique _ _
      assoc _ _ _ _ := toUnit_unique _ _ }
  EnrichedCat.of SSet.{u} PUnit.{u + 1}

private def unitToObject {C : SmallSimplicialCategory.{u}} (x : C) : unitCategory ⟶ C where
  obj _ := x
  map _ _ := eId _ x
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change toUnit _ ≫ eId SSet.{u} x = (eId SSet.{u} x ⊗ₘ eId SSet.{u} x) ≫ eComp SSet.{u} x x x
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    change (eId SSet.{u} x).app d PUnit.unit =
      (eComp SSet.{u} x x x).app d ((eId SSet.{u} x).app d PUnit.unit, (eId SSet.{u} x).app d PUnit.unit)
    exact congr($(e_id_comp SSet.{u} x x).app d ((eId SSet.{u} x).app d PUnit.unit)).symm

private theorem nerveUnit_hom_ext {T : SSet.{u}} (f g : T ⟶ (N).obj unitCategory) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ Subsingleton.elim (α := PUnit) _ _) fun _ _ ↦ ?_
  apply toUnit_unique

/-- The canonical cylinder at an object with terminal endomorphism
simplicial set is the constant identity cylinder. -/
theorem coherentHomCylinder_of_isTerminal {C : SmallSimplicialCategory.{u}} (x : C)
    (hx : IsTerminal (x ⟶[SSet.{u}] x)) :
    coherentHomCylinder x x = SSet.const ((vtx C).symm x) := by
  let z : unitCategory := PUnit.unit
  let F := unitToObject x
  have hi : IsIso (eId SSet.{u} x) := isIso_of_isTerminal isTerminalTensorUnit hx _
  apply (cancel_epi (eId SSet.{u} x ▷ Δ[1])).1
  have h := coherentHomCylinder_naturality F z z
  change (eId SSet.{u} x ▷ Δ[1]) ≫ coherentHomCylinder x x = _ at h
  rw [h, nerveUnit_hom_ext (coherentHomCylinder z z) (SSet.const ((vtx unitCategory).symm z)),
    SSet.const_comp, nerveMap_vertex_of_object, SSet.comp_const]
  rfl

end

end HigherToposTheory
