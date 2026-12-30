module

public import HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary

import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary
import all HigherToposTheory.Chapter6.SliceConnectivity
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter1.SimplicialJoin

/-!
# Identifying the original relative sphere terms

The projection from the triangle's iterated slice retains the specified
vertices and sends the target sphere evaluation and its unit to the
original source slice.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private def edgeRelabel {C : SSet.{u}} {x y x' y' : C _⦋0⦌}
    (f : Edge x y) (hx : x = x') (hy : y = y') : Edge x' y' :=
  ⟨f.edge, f.src_eq.trans hx, f.tgt_eq.trans hy⟩

/-- Point-slice map with the target written using a specified equality
of the actual image vertex. -/
def pointSliceMapTo {C D : SSet.{u}} (F : C ⟶ D) {a : C _⦋0⦌} {b : D _⦋0⦌}
    (h : F.app (op ⦋0⦌) a = b) : pointSlice C a ⟶ pointSlice D b :=
  pointSliceMap F a ≫ eqToHom (congrArg (pointSlice D) h)

theorem pointSliceMapTo_trivialKanFibrations {C D : SSet.{u}} {F : C ⟶ D}
    (hF : IsRightFibration F) {a : C _⦋0⦌} {b : D _⦋0⦌}
    (h : F.app (op ⦋0⦌) a = b) : trivialKanFibrations (pointSliceMapTo F h) :=
  trivialKanFibrations.comp_mem _ _ (hF.trivialKanFibrations_pointSliceMap a)
    (trivialKanFibrations.of_isIso _)

private theorem pointSliceMapTo_vertex {C D : SSet.{u}} (F : C ⟶ D)
    {a a' : C _⦋0⦌} {b b' : D _⦋0⦌} (h : F.app (op ⦋0⦌) a = b) (h' : F.app (op ⦋0⦌) a' = b')
    (f : Edge a' a) :
    (pointSliceMapTo F h).app (op ⦋0⦌) (overcategoryVertex f) =
      overcategoryVertex (edgeRelabel (f.map F) h' h) := by
  subst b
  subst b'
  rw [pointSliceMapTo, eqToHom_refl, Category.comp_id, pointSliceMap_overcategoryVertex]
  exact congrArg overcategoryVertex (Edge.ext rfl)

/-- A sphere evaluation and its literal unit are sent to the corresponding
sphere evaluation and unit in the target of a right-fibration equivalence. -/
def SphereTruncation.mapRightFibrationEquivalence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hF : IsRightFibration F) (hE : categoricalEquivalences F)
    {a : C _⦋0⦌} {b : D _⦋0⦌} (h : F.app (op ⦋0⦌) a = b) {n : ℕ}
    (τ : SphereTruncation a n) : SphereTruncation b n := by
  let Q := pointSliceMapTo F h
  let ev := edgeRelabel (τ.evaluation.map F) rfl h
  have hQ := categorical_of_trivial (pointSliceMapTo_trivialKanFibrations hF h)
  have hEv : Q.app (op ⦋0⦌) (overcategoryVertex τ.evaluation) = overcategoryVertex ev :=
    pointSliceMapTo_vertex F h rfl τ.evaluation
  let u := edgeRelabel (τ.unit.map Q) hEv rfl
  refine ⟨τ.cone ≫ F, ?_,
    (isLimitDiagram_comp_iff_of_categoricalEquivalences hE τ.cone).2 τ.isLimit,
    _, ev, ?_, Q.app (op ⦋0⦌) τ.object, u, ?_⟩
  · rw [← Category.assoc, τ.cone_restrict, SSet.const_comp, h]
  · change SSet.yonedaEquiv.symm (τ.evaluation.map F).edge = sphereEvaluationEdge n ≫ τ.cone ≫ F
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, τ.evaluation_eq, Category.assoc]
  · exact truncationUnit_map hQ 0 τ.unit τ.isLocalization

theorem SphereTruncation.mapRightFibrationEquivalence_object {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} (hF : IsRightFibration F)
    (hE : categoricalEquivalences F) {a : C _⦋0⦌} {b : D _⦋0⦌}
    (h : F.app (op ⦋0⦌) a = b) {n : ℕ} (τ : SphereTruncation a n) :
    (τ.mapRightFibrationEquivalence hF hE h).object =
      (pointSliceMapTo F h).app (op ⦋0⦌) τ.object := by
  rfl

section Triangle

variable {C : SSet.{u}} {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}

def sphereSliceProjection (g : Edge y z) : pointSlice (pointSlice C z) (overcategoryVertex g) ⟶
    pointSlice C y :=
  pointSliceMapTo (simplicialOvercategoryProjection (pointClass z)) (pointProjection_vertex g)

theorem sphereSliceProjection_trivialKanFibrations [C.Quasicategory] (g : Edge y z) :
    trivialKanFibrations (sphereSliceProjection g) :=
  pointSliceMapTo_trivialKanFibrations (isRightFibration_simplicialOvercategoryProjection _) _

theorem sphereSliceProjection_triangleVertex [C.Quasicategory] (σ : Edge.CompStruct f g h) :
    (sphereSliceProjection g).app (op ⦋0⦌) (overcategoryVertex (triangleEdgeInSlice σ)) =
      overcategoryVertex f := by
  change (pointSliceMapTo (simplicialOvercategoryProjection (pointClass z)) (pointProjection_vertex g)).app
    (op ⦋0⦌) _ = _
  rw [pointSliceMapTo_vertex _ (pointProjection_vertex g) (pointProjection_vertex h)]
  congr 1
  apply Edge.ext
  exact SSet.yonedaEquiv.symm.injective (triangleEdgeInSlice_projection σ)

/-- The target sphere formed from the actual arrow in the slice of the
supplied triangle is the sphere of the original first arrow. Its unit is
the image of the same original unit. -/
def triangleTargetSphere [C.Quasicategory] (σ : Edge.CompStruct f g h) {i : ℕ}
    (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i) :
    SphereTruncation (overcategoryVertex f) i :=
  υ.mapRightFibrationEquivalence
    (isRightFibration_of_trivialKanFibrations (sphereSliceProjection_trivialKanFibrations g))
    (categorical_of_trivial (sphereSliceProjection_trivialKanFibrations g))
    (sphereSliceProjection_triangleVertex σ)

end Triangle

private theorem joinExtension_inl {K L C : SSet.{u}} (p : L ⟶ C) (q : K ⟶ simplicialOvercategory p) :
    simplicialJoinInl K L ≫ joinExtension p q = q ≫ simplicialOvercategoryProjection p :=
  (simplicialOvercategoryProjection_homEquiv p q).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the reassociated diagram to the first factor composes its
original classifier with the actual slice projection. -/
theorem diagramSliceReassociation_source {K L C : SSet.{u}} (p : L ⟶ C)
    (q : K ⟶ simplicialOvercategory p) :
    (diagramSliceReassociation p q).hom ≫
      simplicialOvercategoryRestrict (simplicialJoinInl K L)
        (simplicialOvercategoryProjection_homEquiv p q).symm =
      simplicialOvercategoryPostcomp q (simplicialOvercategoryProjection p) := by
  let T := simplicialOvercategory q
  let F := simplicialOvercategoryProjection p
  apply (simplicialOvercategoryHomEquiv (q ≫ F) T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict]
  change _ ≫ joinExtension (joinExtension p q) ((diagramSliceReassociation p q).hom) = _
  rw [show
    joinExtension (joinExtension p q) ((diagramSliceReassociation p q).hom) =
      (simplicialJoinAssociator T K L).inv ≫ joinExtension p (joinExtension q (𝟙 T)) from by
        simpa only [Category.id_comp] using diagramSliceReassociation_probe p q (𝟙 T)]
  have hpost := simplicialOvercategoryHomEquiv_postcomp q F (𝟙 T)
  rw [Category.id_comp] at hpost
  rw [hpost, simplicialOvercategoryProjection_homEquiv, ← Category.assoc]
  congr 1
  rw [Iso.comp_inv_eq]
  exact (simplicialJoinInl_comp_associator T K L).symm

set_option backward.isDefEq.respectTransparency false in
theorem nativeBaseIso_source {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    (nativeBaseIso f).hom ≫ edgeSourceSlice f =
      pointSliceMapTo (simplicialOvercategoryProjection (pointClass y)) (pointProjection_vertex f) := by
  have hδ : (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) ≫ joinPointIso.hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [HigherToposTheory.simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  let p := pointClass y
  let q := pointClass (overcategoryVertex f)
  let F := simplicialOvercategoryProjection p
  have hsource : q ≫ F = pointClass x := by
    rw [SSet.const_comp, pointProjection_vertex f]
  have h : (restrictIso joinPointIso.symm (rightConeDiagram_point f)).hom ≫ edgeSourceSlice f =
      simplicialOvercategoryRestrict (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
        (p := rightConeDiagram f (Δ[0] : SSet.{u}))
        ((congrArg (simplicialJoinInl _ _ ≫ ·) (const_overcategory_join f)).symm.trans
          ((joinExtension_inl p q).trans hsource)) := by
    let α := const_overcategory_join (K := (Δ[0] : SSet.{u})) f
    change (restrictIso joinPointIso.symm (rightConeDiagram_point f)).hom ≫ edgeSourceSlice f =
      simplicialOvercategoryRestrict (p := rightConeDiagram f (Δ[0] : SSet.{u}))
        (simplicialJoinInl _ _) ((congrArg (simplicialJoinInl _ _ ≫ ·) α).symm.trans
          ((joinExtension_inl p q).trans hsource))
    change simplicialOvercategoryRestrict joinPointIso.inv (rightConeDiagram_point f) ≫
      simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2)) _ = _
    rw [restrict_comp]
    exact restrict_congr ((Iso.eq_comp_inv joinPointIso).2 hδ).symm _ _
  rw [nativeBaseIso, Iso.trans_hom, Category.assoc, h]
  simp only [rightConeSliceIso, Iso.trans_hom, eqToIso.hom, Category.assoc]
  rw [restrict_diagram_eq (const_overcategory_join f) (show q ≫ F = pointClass x from hsource)
    (joinExtension_inl p q) _, ← Category.assoc, diagramSliceReassociation_source, pointSliceMapTo,
    pointSliceMap_eq, Category.assoc]
  congr 1
  rw [eqToHom_trans]

private theorem pointSliceMapTo_eq_change {C D : SSet.{u}} (F : C ⟶ D)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (h : F.app (op ⦋0⦌) x = y) :
    pointSliceMapTo F h = simplicialOvercategoryChange (pointClass x) (𝟙 (Δ[0] : SSet.{u})) F
      (by rw [Category.id_comp, SSet.const_comp, h]) := by
  subst y
  rw [pointSliceMapTo, eqToHom_refl, Category.comp_id]
  rfl

theorem pointSliceMapTo_projection {C D : SSet.{u}} (F : C ⟶ D)
    {x : C _⦋0⦌} {y : D _⦋0⦌} (h : F.app (op ⦋0⦌) x = y) :
    pointSliceMapTo F h ≫ simplicialOvercategoryProjection (pointClass y) =
      simplicialOvercategoryProjection (pointClass x) ≫ F := by
  rw [pointSliceMapTo_eq_change, simplicialOvercategoryChange_projection]

theorem pointSliceMapTo_comp {C D E : SSet.{u}} (F : C ⟶ D) (G : D ⟶ E)
    {x : C _⦋0⦌} {y : D _⦋0⦌} {z : E _⦋0⦌} (h : F.app (op ⦋0⦌) x = y)
    (k : G.app (op ⦋0⦌) y = z) :
    pointSliceMapTo F h ≫ pointSliceMapTo G k =
      pointSliceMapTo (F ≫ G) ((congrArg (G.app (op ⦋0⦌) ·) h).trans k) := by
  let T := pointSlice C x
  rw [pointSliceMapTo_eq_change, pointSliceMapTo_eq_change, pointSliceMapTo_eq_change]
  apply (simplicialOvercategoryHomEquiv (pointClass z) T).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange _ _ (F ≫ G) _),
    simplicialOvercategoryHomEquiv_change, ← Category.id_comp (simplicialOvercategoryChange _ _ F _),
    simplicialOvercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.id_comp, Category.assoc, Category.id_comp]

private theorem pointSliceMapTo_congr {C D : SSet.{u}} {F G : C ⟶ D}
    (w : F = G) {x : C _⦋0⦌} {y : D _⦋0⦌} (h : F.app (op ⦋0⦌) x = y)
    (k : G.app (op ⦋0⦌) x = y) : pointSliceMapTo F h = pointSliceMapTo G k := by
  subst G
  rfl

/-- The projection defining the boundary in the source slice agrees with
first sending the target sphere to the original sphere of the first arrow. -/
theorem triangleBoundaryProjection_eq_sphereProjection {C : SSet.{u}} [C.Quasicategory]
    {x y z : C _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (σ : Edge.CompStruct f g h) :
    triangleBoundaryProjection σ =
      pointSliceMapTo (sphereSliceProjection g) (sphereSliceProjection_triangleVertex σ) ≫
        pointSliceMapTo (simplicialOvercategoryProjection (pointClass y)) (pointProjection_vertex f) := by
  rw [triangleBoundaryProjection, ← Category.assoc ((nativeBaseIso (triangleEdgeInSlice σ)).hom),
    nativeBaseIso_source]
  change pointSliceMapTo (simplicialOvercategoryProjection (pointClass (overcategoryVertex g)))
      (pointProjection_vertex (triangleEdgeInSlice σ)) ≫
    pointSliceMapTo (simplicialOvercategoryProjection (pointClass z)) (pointProjection_vertex h) = _
  rw [pointSliceMapTo_comp, pointSliceMapTo_comp]
  have w := pointSliceMapTo_projection (simplicialOvercategoryProjection (pointClass z))
    (pointProjection_vertex g)
  change sphereSliceProjection g ≫ _ = _ at w
  exact pointSliceMapTo_congr w.symm _ _


end

end HigherToposTheory.RelativeHomotopyBoundary
