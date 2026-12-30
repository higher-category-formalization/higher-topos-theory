module

public import HigherToposTheory.Chapter5.HomotopyGroupsUniverseLift
public import HigherToposTheory.Chapter7.SpacesSliceFamilies
public import HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups
public import HigherToposTheory.Chapter6.SphereCotensorGroupObjects
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms
import all HigherToposTheory.Chapter7.SpacesSliceFamilies
import all HigherToposTheory.Chapter4.PointedEvaluationTriangles
import all HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsPointedSpheres
import all HigherToposTheory.Foundations.SimplicialHomotopyGroupsSphereClasses

/-!
# Spheres in a space and the cotensor by the sphere

Let `X` be a Kan complex and `n > 0`. The object `X ^ Sⁿ ⟶ X` of the slice of `spaces` over `X` has
two forms: the function complex `Fun(∂Δ[n + 1], X)` with its evaluation at the last vertex
(`sphereMapSpace`, `sphereMapEvaluation`), and the evaluation `cotensorEvaluation q` of a limit cone
`q` in `spaces`. The group structure is defined on the second form, the pointed spheres are points
of the first form.

- `mapSphereClass z w`: the element of `πₙ(Fun(A, X), f)` given by a map `z : A ⟶ Fun(∂Δ[n + 1], X)`
  over `f : A ⟶ X`. Every element has this form (`exists_mapSphereClass_eq`).
- `pointHomotopyGroupMap n x`: the map from `πₙ(X, x)` to `πₙ(Fun(*, X), x)`, a bijective
  homomorphism for `n > 0`. It sends the class of a pointed sphere to `mapSphereClass` of the
  corresponding map from the point (`exists_pointHomotopyGroupMap_eq`).
- `sphereCotensorComparison hq hlim`: the morphism over `X` from the first form to the second one.
  It is the image of the tautological sphere, so that its composite with the morphism given by `z`
  is the morphism given by the class of `z` (`homMk_spaceOverEdge_comp_sphereCotensorComparison`).

That `sphereCotensorComparison` is an equivalence is not proved. In
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupIsomorphism` it is proved that its composite
with a `0`-truncation is a `0`-truncation.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open SimplicialHomotopyGroup

variable {A B X : KanCat.{u}} {n : ℕ}

/-- The sphere in the space of maps `A ⟶ X` given by a map from `A` to the space of spheres. -/
private def transposeSphere (z : A ⟶ sphereMapSpace X n) :
    (∂Δ[n + 1] : SSet.{u}) ⟶ (ihom A.obj).obj X.obj :=
  curry ((β_ _ _).hom ≫ uncurry z.hom)

private theorem transposeSphere_app (z : A ⟶ sphereMapSpace X n) {f : A ⟶ X}
    (w : z ≫ sphereMapEvaluation X n = f) :
    (transposeSphere z).app (op ⦋0⦌) (boundaryLastVertex n) = homVertex f.hom := by
  subst w
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, homVertex, Equiv.symm_apply_apply, transposeSphere,
    ← curry_natural_left, SSet.yonedaEquiv_symm_zero]
  congr 1

private theorem transposeSphere_comp (z : A ⟶ B) (y : B ⟶ sphereMapSpace X n) :
    transposeSphere (z ≫ y) = transposeSphere y ≫ (MonoidalClosed.pre z.hom).app X.obj := by
  rw [transposeSphere, transposeSphere, curry_pre_app]
  refine congrArg curry ?_
  change _ ≫ uncurry (z.hom ≫ y.hom) = _
  rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

/-- The class in the homotopy group of the space of maps `A ⟶ X` given by a map from `A` to the
space of spheres. -/
def mapSphereClass (z : A ⟶ sphereMapSpace X n) {f : A ⟶ X}
    (w : z ≫ sphereMapEvaluation X n = f) : mapHomotopyGroup n f :=
  sphereClass (uliftSphere (transposeSphere z)) (uliftSphere_app _ (transposeSphere_app z w))

private theorem sphereClass_congr {Y : SSet.{u}} [Y.KanComplex] {y : Y _⦋0⦌}
    {g g' : (∂Δ[n + 1] : SSet.{u}) ⟶ Y} (h : g = g') (hg hg') :
    sphereClass (x := y) g hg = sphereClass g' hg' := by
  subst h
  rfl

/-- Precomposition with `z` sends the class of a family of spheres `y` to the class of `z ≫ y`. -/
theorem map_mapPrecomp_mapSphereClass (z : A ⟶ B) {g : B ⟶ X} {f : A ⟶ X} (w : z ≫ g = f)
    (y : B ⟶ sphereMapSpace X n) (h : y ≫ sphereMapEvaluation X n = g) :
    SimplicialHomotopyGroup.map (mapPrecomp z X) _ (mapPrecomp_mapPoint z g w)
      (mapSphereClass y h) = mapSphereClass (z ≫ y) (by rw [Category.assoc, h, w]) := by
  refine (map_sphereClass _ _ _ _ _).trans ?_
  exact sphereClass_congr (by rw [transposeSphere_comp, uliftSphere_comp]; rfl) _ _

/-- Every element of the homotopy group of the space of maps is the class of a family of spheres. -/
theorem exists_mapSphereClass_eq {f : A ⟶ X} (a : mapHomotopyGroup n f) :
    ∃ (z : A ⟶ sphereMapSpace X n) (w : z ≫ sphereMapEvaluation X n = f),
      mapSphereClass z w = a := by
  obtain ⟨g, hg, rfl⟩ := exists_sphereClass_eq a
  obtain ⟨g, rfl⟩ := exists_uliftSphere_eq g
  let z : A ⟶ sphereMapSpace X n := ObjectProperty.homMk (curry ((β_ _ _).hom ≫ uncurry g))
  have hz : transposeSphere z = g := by
    change curry (_ ≫ uncurry (curry _)) = g
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have w : z ≫ sphereMapEvaluation X n = f := by
    have h : homVertex (z ≫ sphereMapEvaluation X n).hom = homVertex f.hom := by
      rw [← transposeSphere_app z rfl, hz]
      exact ULift.up_injective ((uliftSphere_app g rfl).symm.trans hg)
    apply ObjectProperty.hom_ext
    rw [← lift_homVertex_ev (z ≫ sphereMapEvaluation X n).hom, h, lift_homVertex_ev]
  exact ⟨z, w, sphereClass_congr (by rw [hz]) _ _⟩

/-! ### Spheres in the space of maps from a point -/

section Point

variable (x : X.obj _⦋0⦌)

/-- A space is the space of maps from the point. -/
private def pointCotensor (X : KanCat.{u}) : X.obj ⟶ (ihom onePointSpace.{u}.obj).obj X.obj :=
  (unitNatIso.app X.obj).hom

private instance : IsIso (pointCotensor X) :=
  inferInstanceAs (IsIso (unitNatIso.app X.obj).hom)

private theorem pointCotensor_eq (X : KanCat.{u}) : pointCotensor X = curry (snd _ _) :=
  (curry_uncurry _).symm.trans (congrArg curry (uncurry_unitNatIso X.obj))

private theorem pointCotensor_app :
    (pointCotensor X).app (op ⦋0⦌) x = homVertex (pointHom x).hom := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, homVertex, Equiv.symm_apply_apply, pointCotensor_eq,
    ← curry_natural_left, SSet.yonedaEquiv_symm_zero, whiskerLeft_snd]
  exact congrArg curry ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)

/-- The homotopy group of a space at `x` is the homotopy group of the space of maps from the point,
in the universe of `spaces`. -/
def pointHomotopyGroupMap (n : ℕ) (x : X.obj _⦋0⦌) :
    SimplicialHomotopyGroup X.obj n x → mapHomotopyGroup n (pointHom x) :=
  SimplicialHomotopyGroup.map ((SSet.uliftFunctor.{u + 1, u}).map (pointCotensor X)) _
    (congrArg ULift.up (pointCotensor_app x)) ∘ uliftMap X.obj n x

/-- The map `pointHomotopyGroupMap` is multiplicative. -/
theorem pointHomotopyGroupMap_mul
    (a b : letI := X.property; SimplicialHomotopyGroup X.obj (n + 1) x) :
    letI := X.property
    pointHomotopyGroupMap (n + 1) x (a * b) =
      pointHomotopyGroupMap (n + 1) x a * pointHomotopyGroupMap (n + 1) x b := by
  let := X.property
  rw [pointHomotopyGroupMap, Function.comp_apply, uliftMap_mul]
  exact SimplicialHomotopyGroup.map_mul _ _ _ _ _

/-- The map `pointHomotopyGroupMap` is bijective in positive degrees. -/
theorem bijective_pointHomotopyGroupMap (n : ℕ) (x : X.obj _⦋0⦌) :
    Function.Bijective (pointHomotopyGroupMap (n + 1) x) := by
  let := X.property
  refine Function.Bijective.comp ?_ (bijective_uliftMap X.obj n x)
  exact map_bijective_of_trivialKanFibrations (trivialKanFibrations.of_isIso _) _ _

/-- The map from the point to the space of spheres given by a pointed sphere. -/
def pointedSphereHom (v : (pointedSphereMapSpace X n x).obj _⦋0⦌) :
    onePointSpace.{u} ⟶ sphereMapSpace X n :=
  pointHom v ≫ pointedSphereMapInclusion X n x

/-- The evaluation of a pointed sphere at the last vertex is the base point. -/
theorem pointedSphereHom_evaluation (v : (pointedSphereMapSpace X n x).obj _⦋0⦌) :
    pointedSphereHom x v ≫ sphereMapEvaluation X n = pointHom x := by
  apply ObjectProperty.hom_ext
  change (SSet.const v ≫ (pointedSpheres X.obj n x).ι) ≫ evalAtVertex (boundaryLastVertex n) X.obj =
    SSet.const x
  rw [Category.assoc, fiber_ι_comp, SSet.comp_const]

private theorem transposeSphere_pointedSphereHom (v : (pointedSphereMapSpace X n x).obj _⦋0⦌) :
    transposeSphere (pointedSphereHom x v) = pointedSphereMap v ≫ pointCotensor X := by
  have h : (pointedSphereHom x v).hom =
      SSet.const (functionSpaceVertexEquiv _ X.obj (pointedSphereMap v)) := by
    change SSet.const v ≫ (pointedSpheres X.obj n x).ι = _
    rw [SSet.const_comp, pointedSphereMap, Equiv.apply_symm_apply]
    rfl
  rw [transposeSphere, h, uncurry_const, pointCotensor_eq, ← curry_natural_left, whiskerLeft_snd,
    ← Category.assoc, CartesianMonoidalCategory.braiding_hom_fst]

/-- Every element of the homotopy group is the class of a pointed sphere `v`, and its image in the
homotopy group of the space of maps from the point is the class of `v`. -/
theorem exists_pointHomotopyGroupMap_eq (a : SimplicialHomotopyGroup X.obj n x) :
    ∃ v : (pointedSphereMapSpace X n x).obj _⦋0⦌, equivPointedSphereMapSpace X x n a = π₀.mk v ∧
      pointHomotopyGroupMap n x a =
        mapSphereClass (pointedSphereHom x v) (pointedSphereHom_evaluation x v) := by
  let := X.property
  obtain ⟨g, hg, rfl, h⟩ := exists_sphereClass_uliftMap a
  refine ⟨sphereVertex g hg, Equiv.apply_symm_apply _ _, ?_⟩
  rw [pointHomotopyGroupMap, Function.comp_apply, h]
  refine (map_sphereClass _ _ _ _ _).trans (sphereClass_congr ?_ _ _)
  rw [← uliftSphere_comp, transposeSphere_pointedSphereHom, pointedSphereMap_sphereVertex]

end Point

section Comparison

variable {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ spaces.{u}}
  (hq : simplicialJoinInr _ _ ≫ q = SSet.const (spaces.ofKan X)) (hlim : IsLimitDiagram q)

/-- The morphism over `X` from the strict space of spheres in `X` to the cotensor by the sphere,
given by the tautological sphere. -/
def sphereCotensorComparison : HomotopyCategory.mk (spaceOver (sphereMapEvaluation X (n + 1))) ⟶
    HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) :=
  sphereEvaluationHom _ hq hlim
    (mapHomotopyGroupHom n _ (mapSphereClass (𝟙 _) (Category.id_comp _)))

/-- On the morphism given by a map `z` to the strict space of spheres, the comparison is the class
of `z`. -/
theorem homMk_spaceOverEdge_comp_sphereCotensorComparison
    (z : A ⟶ sphereMapSpace X (n + 1)) {f : A ⟶ X}
    (w : z ≫ sphereMapEvaluation X (n + 1) = f) :
    homMk (spaceOverEdge z _ w) ≫ sphereCotensorComparison hq hlim =
      sphereEvaluationHom (spaceOver f) hq hlim (mapHomotopyGroupHom n f (mapSphereClass z w)) := by
  rw [sphereCotensorComparison, homMk_spaceOverEdge_comp_sphereEvaluationHom,
    map_mapPrecomp_mapSphereClass _ w]
  simp only [Category.comp_id]

end Comparison

end

end HigherToposTheory
