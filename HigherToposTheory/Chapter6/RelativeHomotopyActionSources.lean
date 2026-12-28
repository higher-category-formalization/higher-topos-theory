module

public import HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
public import HigherToposTheory.Chapter6.RelativeHomotopyActionPullGroup
import all HigherToposTheory.Chapter6.RelativeHomotopyActionProduct
import all HigherToposTheory.Chapter6.RelativeHomotopyActionPullGroup
import all HigherToposTheory.Chapter6.RelativeHomotopyDegreeZeroActionMult
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.ArrowShapeLimits

/-!
# Groups on the original and reflected degree-one sources

Transport along a pair of slice equivalences agrees with transport along
their composite. The original source uses the given pullback functor and
the localization witnessed by the boundary itself.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open HigherToposTheory.RelativeHomotopyBoundary
open HigherToposTheory.RelativeHomotopySequence
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory

public section

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

namespace RelativeHomotopyActionReconciliation

/-- A comparison through two slice equivalences respects the group transported
along their composite, including both endpoint identifications. -/
private theorem grpObjMapEquiv_triangle
    {A B C : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    [CartesianMonoidalCategory A.HomotopyCategory]
    [CartesianMonoidalCategory B.HomotopyCategory]
    [CartesianMonoidalCategory C.HomotopyCategory]
    {Q : A ⟶ C} {Ψ R : A ⟶ B} {Φ : B ⟶ C}
    (hQ : categoricalEquivalences Q) (hΨ : categoricalEquivalences Ψ)
    (hΦ : categoricalEquivalences Φ) (hQR : Q = R ≫ Φ) (hR : R = Ψ)
    {a a' : A _⦋0⦌} {b : B _⦋0⦌} {c : C _⦋0⦌} (ha : a = a')
    (hp : Q.app (op ⦋0⦌) a' = Φ.app (op ⦋0⦌) (R.app (op ⦋0⦌) a'))
    (hr : R.app (op ⦋0⦌) a' = Ψ.app (op ⦋0⦌) a)
    (hc : Φ.app (op ⦋0⦌) b = c)
    (G : GrpObj (HomotopyCategory.mk a)) (H : GrpObj (HomotopyCategory.mk b))
    (m : HomotopyCategory.mk (Ψ.app (op ⦋0⦌) a) ⟶ HomotopyCategory.mk b)
    (hm : letI := grpObjMapEquiv hΨ G; letI := H; IsMonHom m) :
    letI := grpObjMapEquiv hQ (grpObjOfEq ha G)
    letI := grpObjOfEq hc (grpObjMapEquiv hΦ H)
    IsMonHom (eqToHom (congrArg HomotopyCategory.mk hp) ≫
      (mapHomotopyCategory Φ).map (eqToHom (congrArg HomotopyCategory.mk hr) ≫ m) ≫
      eqToHom (congrArg HomotopyCategory.mk hc)) := by
  subst R Q a' c
  have hG : grpObjMapEquiv hΦ (grpObjMapEquiv hΨ G) = grpObjMapEquiv hQ G := by
    refine grpObjMapEquiv_unique hQ G (grpObjMapEquiv hΦ (grpObjMapEquiv hΨ G)) ?_
    intro Z u v
    have hmap (p : Z ⟶ HomotopyCategory.mk a) : (mapHomotopyCategory (Ψ ≫ Φ)).map p =
        (mapHomotopyCategory Φ).map ((mapHomotopyCategory Ψ).map p) := by
      have h := Functor.congr_hom (mapHomotopyCategory_comp_eq Ψ Φ) p
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
      exact h
    rw [hmap, hmap, hmap]
    exact (congrArg (mapHomotopyCategory Φ).map (grpObjMapEquiv_mul hΨ G u v)).trans
      (grpObjMapEquiv_mul hΦ (grpObjMapEquiv hΨ G) _ _)
  simp only [eqToHom_refl, Category.id_comp]
  erw [eqToHom_refl, Category.comp_id]
  change @IsMonHom _ _ _ _ _ (grpObjMapEquiv hQ G).toMonObj (grpObjMapEquiv hΦ H).toMonObj _
  rw [← hG]
  exact grpObjMapEquiv_isMonHom hΦ _ _ m hm

/-- The canonical `GrpObj` on `(L.pullObj 1).obj` in `ho(pointSlice X x)` obtained by transporting
`canonicalPullObjGrpObj` of `L.seq` along `triangleSliceEquiv h` and `L.pullObj_eq 1`. -/
@[instance_reducible]
def canonicalTrianglePullGrpObj {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory] :
    GrpObj (HomotopyCategory.mk (L.pullObj 1).obj) :=
  let hXz := isInfinityTopos_simplicialOvercategory hX z
  let hXzh := isInfinityTopos_simplicialOvercategory hXz (overcategoryVertex h)
  letI : HasFiniteProducts
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex h)).HomotopyCategory := hXzh.hasFiniteProducts_homotopyCategory
  letI : CartesianMonoidalCategory
      (RelativeHomotopyBoundary.pointSlice (RelativeHomotopyBoundary.pointSlice X z)
        (overcategoryVertex h)).HomotopyCategory :=
    CartesianMonoidalCategory.ofChosenFiniteProducts
      (getLimitCone (.empty _)) (fun A B ↦ getLimitCone (pair A B))
  let grpS := canonicalPullObjGrpObj hXz L.seq
  let grpΦ := grpObjMapEquiv (categoricalEquivalences_triangleSliceEquiv h) grpS
  grpObjOfEq (L.pullObj_obj_eq 1).symm grpΦ

/-- The canonical `GrpObj` on `discreteObj (L.isTruncatedObject_pull 1)` in `Disc(X_{/x})`. -/
@[instance_reducible]
def canonicalTrianglePullGrpObjInDisc {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h} (L : RelativeHomotopyTriangleSequence σ)
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    GrpObj (HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull 1)) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) :=
  letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  letI : GrpObj (HomotopyCategory.mk (discreteObj (L.isTruncatedObject_pull 1)).val) :=
    canonicalTrianglePullGrpObj hX L
  (existsUnique_grpObj_discreteObjectsCategory (discreteObj (L.isTruncatedObject_pull 1))).exists.choose

/-- The canonical pulled-back `GrpObj` on the original source object
`F_x((sphereSliceProjection g)(τ.object))` in `ho(pointSlice X x)`. -/
@[instance_reducible]
def originalSourceGrpObj {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory] :
    GrpObj (HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌)
      ((sphereSliceProjection g).app (op ⦋0⦌) τ.object))) :=
  (existsUnique_originalSourceGrpObj hX τ F hF B.originalSphereUnit_isLocalization).exists.choose

/-- The canonical pulled-back `GrpObj` on `RelativeHomotopyBoundary.discreteVertex B.sourceTruncated` in `Disc(X_{/x})`. -/
@[instance_reducible]
def originalSourceGrpObjInDisc {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x))] :
    letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory _
    GrpObj (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated) :
      discreteObjectsCategory (RelativeHomotopyBoundary.pointSlice X x)) :=
  letI : (truncatedObjects 0 (RelativeHomotopyBoundary.pointSlice X x) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  letI : GrpObj (HomotopyCategory.mk (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated).val) :=
    originalSourceGrpObj hX hF B
  (existsUnique_grpObj_discreteObjectsCategory
    (RelativeHomotopyBoundary.discreteVertex B.sourceTruncated)).exists.choose

/-- The original reflection preserves multiplication and the unit. -/
theorem originalSphereUnit_isMonHom {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    {σ : Edge.CompStruct f g h}
    {τ : SphereTruncation (overcategoryVertex g) 1}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) 0}
    {F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    [CartesianMonoidalCategory (RelativeHomotopyBoundary.pointSlice X x).HomotopyCategory] :
    letI := originalSourceEvalGrpObj hX (f := f) τ F hF
    letI := originalSourceGrpObj hX hF B
    IsMonHom (homMk (originalSphereUnit τ (typedSlicePullback f F))) :=
  (existsUnique_originalSourceGrpObj hX τ F hF B.originalSphereUnit_isLocalization).exists.choose_spec

end RelativeHomotopyActionReconciliation

end

end

end HigherToposTheory
