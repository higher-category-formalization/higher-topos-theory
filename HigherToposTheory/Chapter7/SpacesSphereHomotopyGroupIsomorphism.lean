module

public import HigherToposTheory.Chapter7.SpacesFibrewiseEquivalences
public import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import all HigherToposTheory.Chapter7.SpacesSphereHomotopyGroups
import Mathlib.Algebra.Group.Ext

/-!
# The homotopy groups of a space, as groups

[HTT Remark 6.5.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678) (April 9, 2017,
printed p. 660): if `X` is a space with a base point `x : * ⟶ X`, then `x^* πₙ(X)` can be identified
with the `n`-th homotopy group of `X` with base point `x`. We prove this as an isomorphism of groups
for `n > 0`.

Let `(t, b)` be the homotopy group `πₙ(X)` in the sense of HTT Definition 6.5.1.1. A `0`-truncation
`τ` from the cotensor `X ^ Sⁿ ⟶ X` to `t` determines the structure of a group object on `t`
(`HigherToposTheory.Chapter7.SphereHomotopyGroupObjects`). Its composite `σ` with the comparison
`sphereCotensorComparison` from the function complex `Fun(∂Δ[n + 1], X)` determines a bijection `E`
from the simplicial homotopy group `πₙ(X, x)` to the set of path components of `x^* t`
(`simplicialHomotopyGroupEquiv`).

- `isLocalizationMorphism_of_sphereCotensorComparison`: the morphism `σ` is a `0`-truncation.
- `fibreComponentsFunctor P`: the functor which sends an object `v` over `X` to the set of path
  components of `x^* v`. It is corepresented by `x : * ⟶ X` (`fibreComponentsCorepresentableBy`). So
  its value at a group object has exactly one group structure whose multiplication is induced by the
  one of the group object (`existsUnique_group_fibreComponents`).
- `simplicialHomotopyGroupEquiv_mul`: the bijection `E` is a homomorphism for this group structure,
  for every truncation `τ`.
- `IsSphereHomotopyGroup.exists_mulEquiv_simplicialHomotopyGroup`: every homotopy group `(t, b)` has
  such a truncation `τ`, for which moreover `b` is the unit.

The case `n = 0` is a statement on pointed sets, see
`IsSphereHomotopyGroup.exists_truncationEdge_equiv` in
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupsDetermined`. The naturality in `(X, x)` is in
`HigherToposTheory.Chapter7.SpacesSphereHomotopyGroupNaturality`.

The group structure on `t` comes from the simplicial homotopy groups of the spaces of maps to `X`.
HTT uses the comultiplication, a map from `Sⁿ` to the wedge of two spheres. The two multiplications
agree by `HigherToposTheory.Chapter7.SphereComultiplication`.

## Method

The maps from `x : * ⟶ X` to `X ^ Sⁿ` over `X` are the elements of `πₙ(Map(*, X), x)`, by an
isomorphism of groups (`sphereEvaluationHom_mul`), and `Map(*, X)` is `X`. The maps from `x` to `t`
are the path components of `x^* t`, and `τ` is a homomorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe u w v₁ u₁

namespace HigherToposTheory

noncomputable section

/-! ### Groups of points of a group object -/

section Corepresentable

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] {Φ : C ⥤ Type w} {d : C}

/-- Let `Φ` be a corepresentable functor to sets and `T` a group object. Then `Φ T` has exactly one
group structure whose multiplication is induced by the one of `T`. -/
theorem existsUnique_group_of_corepresentableBy (h : Φ.CorepresentableBy d) (T : C) [GrpObj T] :
    ∃! _M : Group (Φ.obj T), ∀ c : Φ.obj (T ⊗ T),
      Φ.map μ[T] c = Φ.map (fst T T) c * Φ.map (snd T T) c := by
  let M : Group (Φ.obj T) := h.homEquiv.symm.group
  have hM (a b : d ⟶ T) : h.homEquiv (a * b) = h.homEquiv a * h.homEquiv b :=
    ((Equiv.mul_def h.homEquiv.symm _ _).trans (by simp)).symm
  refine ⟨M, fun c ↦ ?_, fun M' hM' ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := h.homEquiv.surjective c
    rw [← h.homEquiv_comp, ← h.homEquiv_comp, ← h.homEquiv_comp, ← hM, Hom.mul_def]
    congr 2
    exact (Category.comp_id c).symm.trans (by rw [← lift_fst_snd, comp_lift])
  · refine Group.ext ?_
    ext a b
    obtain ⟨a, rfl⟩ := h.homEquiv.surjective a
    obtain ⟨b, rfl⟩ := h.homEquiv.surjective b
    have := hM' (h.homEquiv (lift a b))
    rw [← h.homEquiv_comp, ← h.homEquiv_comp, ← h.homEquiv_comp, lift_fst, lift_snd] at this
    exact this.symm.trans (hM a b)

/-- The points `d ⟶ T` multiply as the elements of `Φ T`. -/
theorem homEquiv_mul_of_corepresentableBy (h : Φ.CorepresentableBy d) {T : C} [GrpObj T]
    [Group (Φ.obj T)] (hM : ∀ c : Φ.obj (T ⊗ T),
      Φ.map μ[T] c = Φ.map (fst T T) c * Φ.map (snd T T) c) (a b : d ⟶ T) :
    h.homEquiv (a * b) = h.homEquiv a * h.homEquiv b := by
  have := hM (h.homEquiv (lift a b))
  rwa [← h.homEquiv_comp, ← h.homEquiv_comp, ← h.homEquiv_comp, lift_fst, lift_snd] at this

/-- A morphism to `T` which is the unit sends every element to `1`. -/
theorem map_eq_one_of_corepresentableBy (h : Φ.CorepresentableBy d) {Z T : C} [GrpObj T]
    [Group (Φ.obj T)] (hM : ∀ c : Φ.obj (T ⊗ T),
      Φ.map μ[T] c = Φ.map (fst T T) c * Φ.map (snd T T) c) {b : Z ⟶ T}
    (hb : b = toUnit _ ≫ η[T]) (c : Φ.obj Z) : Φ.map b c = 1 := by
  obtain ⟨c, rfl⟩ := h.homEquiv.surjective c
  have h₁ : c ≫ b = 1 := by
    rw [hb, ← Category.assoc, Hom.one_def]
    exact congrArg (· ≫ _) (toUnit_unique _ _)
  rw [← h.homEquiv_comp, h₁]
  have := homEquiv_mul_of_corepresentableBy h hM (1 : d ⟶ T) 1
  rwa [mul_one, left_eq_mul] at this

end Corepresentable

variable {X : KanCat.{u}} {x : X.obj _⦋0⦌}

/-- The path components of the fibres over `x`, as a functor on the homotopy category of the slice
over `X`. -/
@[expose] def fibreComponentsFunctor
    (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u})) (SSet.const (spaces.ofKan X))
      (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)) :
    (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory ⥤ Type u :=
  mapHomotopyCategory P.functor ⋙ mapHomotopyCategory (simplicialOvercategoryProjection _) ⋙
    spacesπ₀

variable (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
    (SSet.const (spaces.ofKan X)) (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge))

/-- The path components of the fibre over `x` are corepresented by `x : * ⟶ X`. -/
def fibreComponentsCorepresentableBy :
    (fibreComponentsFunctor P).CorepresentableBy
      (HomotopyCategory.mk (spaceOver (pointHom x))) where
  homEquiv {w} := Equiv.ofBijective
    (fibrePoint P (v := HomotopyCategory.objEquiv w)) (bijective_fibrePoint P)
  homEquiv_comp φ ψ := (fibreComponentsMap_fibrePoint P ψ φ).symm

/-- The set of path components of the fibre over `x` of a group object `T` of the homotopy category
of the slice over `X` has exactly one group structure whose multiplication is induced by the one of
`T`. -/
theorem existsUnique_group_fibreComponents
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory]
    (T : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory) [GrpObj T] :
    ∃! _M : Group ((fibreComponentsFunctor P).obj T), ∀ c,
      (fibreComponentsFunctor P).map μ[T] c =
        (fibreComponentsFunctor P).map (fst T T) c * (fibreComponentsFunctor P).map (snd T T) c :=
  existsUnique_group_of_corepresentableBy (fibreComponentsCorepresentableBy P) T

/-! ### The comparison of the group structures -/

section

variable {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶
    spaces.{u}} (hq : simplicialJoinInr _ _ ≫ q = SSet.const (spaces.ofKan X))
  (hlim : IsLimitDiagram q)
  {t : (simplicialOvercategory
    (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
  {τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t}
  {σ : Edge (sphereVertex X (n + 1)) t}

private theorem bijective_comp_truncation {v : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌} {τ : Edge v t}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    Function.Bijective fun ψ : HomotopyCategory.mk (spaceOver (pointHom x)) ⟶
      HomotopyCategory.mk v ↦ ψ ≫ homMk τ := by
  obtain ⟨P⟩ := nonempty_slicePullback
    isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration
      (spacesEdgeOfHom (pointHom x))
  refine (Function.Bijective.of_comp_iff' (bijective_fibrePoint P) _).1 ?_
  refine (congrArg Function.Bijective (funext fun ψ ↦ fibreComponentsMap_fibrePoint P ψ _)).mp ?_
  exact (bijective_spacesπ₀_functor_map P τ hτ).2.2.comp (bijective_fibrePoint P)

variable (x) in
/-- The element of `Map(x, X ^ Sⁿ⁺¹)` given by an element of the simplicial homotopy group. -/
private def groupPoint : SimplicialHomotopyGroup X.obj (n + 1) x →
    (HomotopyCategory.mk (spaceOver (pointHom x)) ⟶
      HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :=
  fun g ↦ sphereEvaluationHom _ hq hlim
    (mapHomotopyGroupHom n (pointHom x) (pointHomotopyGroupMap (n + 1) x g))

private theorem bijective_groupPoint : Function.Bijective (groupPoint x hq hlim) :=
  ((bijective_sphereEvaluationHom hq hlim).comp (bijective_mapHomotopyGroupHom _)).comp
    (bijective_pointHomotopyGroupMap n x)

private theorem exists_groupPoint_eq (g : SimplicialHomotopyGroup X.obj (n + 1) x) :
    ∃ s, equivPointedSphereMapSpace X x (n + 1) g = π₀.mk s ∧
      homMk (spaceOverEdge (pointedSphereHom x s) (sphereMapEvaluation X (n + 1))
        (pointedSphereHom_evaluation x s)) ≫ sphereCotensorComparison hq hlim =
          groupPoint x hq hlim g := by
  obtain ⟨s, hs, h⟩ := exists_pointHomotopyGroupMap_eq x g
  refine ⟨s, hs, ?_⟩
  rw [homMk_spaceOverEdge_comp_sphereCotensorComparison, groupPoint, h]

include hlim in
private theorem exists_isIso_sphereVertex : ∃ e₀ : HomotopyCategory.mk (sphereVertex X (n + 1)) ⟶
    HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))), IsIso e₀ := by
  obtain ⟨A, -, -, -, ev, e₀, h, h', -⟩ := exists_sphereVertex_comparison hq hlim
  rw [h]
  exact ⟨_, h'⟩

private theorem isLocalizationMorphism_of_isIso_comp {D : SSet.{u + 1}} [D.Quasicategory]
    {a b c : D _⦋0⦌} {f : Edge a c} {e : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b}
    (he : IsIso e) {g : Edge b c} (h : homMk f = e ≫ homMk g)
    (hg : IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm g.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 D) (SSet.yonedaEquiv.symm f.edge) := by
  rw [isLocalizationMorphism_zero_iff_bijective] at hg ⊢
  refine ⟨hg.1, fun z hz ↦ ?_⟩
  refine (congrArg Function.Bijective (funext fun s ↦ ?_)).mp
    (((asIso e).homFromEquiv (Z := HomotopyCategory.mk z)).symm.bijective.comp (hg.2 z hz))
  simp [h]

/-- Let `τ` be a `0`-truncation from the cotensor `X ^ Sⁿ⁺¹ ⟶ X` to `t`. Its composite `σ` with the
comparison from the function complex `Fun(∂Δ[n + 2], X)` is a `0`-truncation. -/
theorem isLocalizationMorphism_of_sphereCotensorComparison
    (hσ : homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge) := by
  let : (simplicialOvercategory
      (SSet.const (spaces.ofKan X) : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e₀, he₀⟩ := exists_isIso_sphereVertex hq hlim
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Edge (sphereVertex X (n + 1)) t, homMk σ₀ = e₀ ≫ homMk τ :=
    SliceClassification.exists_homMk_eq _
  have h₀ := isLocalizationMorphism_of_isIso_comp he₀ hσ₀ hτ
  have ht := ((isLocalizationMorphism_zero_iff_bijective _).1 h₀).1
  obtain ⟨i, hi⟩ := (((isLocalizationMorphism_zero_iff_bijective _).1 h₀).2 t ht).2 (homMk σ)
  obtain ⟨i, rfl⟩ := SliceClassification.exists_homMk_eq i
  change homMk σ₀ ≫ homMk i = homMk σ at hi
  have hi' : IsIso (homMk i) := by
    refine isIso_homMk_of_fibres i fun x ↦ ?_
    obtain ⟨P⟩ := nonempty_slicePullback
      isInfinityTopos_spaces.{u}.connectivityAmbient.isCartesianFibration
        (spacesEdgeOfHom (pointHom x))
    have hd := (bijective_spacesπ₀_functor_map P σ₀ h₀).2.1
    refine ⟨P, isIso_of_bijective_spacesπ₀_map hd hd _ ?_⟩
    refine (Function.Bijective.of_comp_iff _ (simplicialHomotopyGroupEquiv P h₀).bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp (((bijective_fibrePoint P).comp
      (bijective_comp_truncation hτ)).comp (bijective_groupPoint (x := x) hq hlim))
    obtain ⟨s, hs, h⟩ := exists_groupPoint_eq hq hlim g
    refine Eq.trans ?_ (congrArg (fibreComponentsMap P (homMk i))
      (simplicialHomotopyGroupEquiv_eq_fibrePoint P h₀ g s hs)).symm
    rw [fibreComponentsMap_fibrePoint, Category.assoc, hi, hσ, ← Category.assoc, h]
    rfl
  obtain ⟨j, hj⟩ := SliceClassification.exists_homMk_eq (inv (homMk i))
  rw [isLocalizationMorphism_zero_iff_bijective] at h₀ ⊢
  refine ⟨ht, fun z hz ↦ ?_⟩
  refine (congrArg Function.Bijective (funext fun s ↦ ?_)).mp ((h₀.2 z hz).comp
    ((asIso (homMk i)).homFromEquiv (Z := HomotopyCategory.mk z)).symm.bijective)
  simp [← hi]

/-- The bijection of HTT Remark 6.5.1.6, as a map to the components of the fibre of `t`. -/
abbrev fibreHomotopyGroupEquiv
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge)) :
    SimplicialHomotopyGroup X.obj (n + 1) x ≃
      (fibreComponentsFunctor P).obj (HomotopyCategory.mk t) :=
  simplicialHomotopyGroupEquiv P hσ

/-- The bijection of HTT Remark 6.5.1.6 in terms of the maps from `x` to `t` over `X`. -/
private theorem simplicialHomotopyGroupEquiv_eq_groupPoint
    (hστ : homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ)
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    (g : SimplicialHomotopyGroup X.obj (n + 1) x) :
    fibreHomotopyGroupEquiv P hσ g =
      (fibreComponentsCorepresentableBy P).homEquiv (groupPoint x hq hlim g ≫ homMk τ) := by
  obtain ⟨s, hs, h⟩ := exists_groupPoint_eq hq hlim g
  change simplicialHomotopyGroupEquiv P hσ g = fibrePoint P (groupPoint x hq hlim g ≫ homMk τ)
  rw [simplicialHomotopyGroupEquiv_eq_fibrePoint P hσ g s hs, hστ, ← Category.assoc, h]

variable [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (spaces.ofKan X) :
  (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).HomotopyCategory]

/-- **The bijection is a homomorphism.** Let `τ` be a homomorphism from the group object
`X ^ Sⁿ⁺¹ ⟶ X` to a group object `t` over `X`, and suppose that its composite `σ` with the
comparison from the function complex is a `0`-truncation. The set of path components of `x^* t` has
the group structure whose multiplication is induced by the one of `t`. Then the bijection of HTT
Remark 6.5.1.6 given by `σ` is a homomorphism from the simplicial homotopy group `πₙ₊₁(X, x)`. -/
theorem simplicialHomotopyGroupEquiv_mul [GrpObj (HomotopyCategory.mk t)]
    (hG : letI := sphereEvaluationGrpObj hq hlim; IsMonHom (homMk τ))
    (hστ : homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ)
    (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge))
    [Group ((fibreComponentsFunctor P).obj (HomotopyCategory.mk t))]
    (hM : ∀ c, (fibreComponentsFunctor P).map μ[HomotopyCategory.mk t] c =
      (fibreComponentsFunctor P).map (fst _ _) c * (fibreComponentsFunctor P).map (snd _ _) c)
    (g h : letI := X.property; SimplicialHomotopyGroup X.obj (n + 1) x) :
    letI := X.property
    fibreHomotopyGroupEquiv P hσ (g * h) =
      fibreHomotopyGroupEquiv P hσ g * fibreHomotopyGroupEquiv P hσ h := by
  let := X.property
  rw [simplicialHomotopyGroupEquiv_eq_groupPoint P hq hlim hστ hσ,
    simplicialHomotopyGroupEquiv_eq_groupPoint P hq hlim hστ hσ,
    simplicialHomotopyGroupEquiv_eq_groupPoint P hq hlim hστ hσ, groupPoint,
    pointHomotopyGroupMap_mul, map_mul, sphereEvaluationHom_mul_comp hq hlim hG]
  exact homEquiv_mul_of_corepresentableBy (fibreComponentsCorepresentableBy P) hM _ _

/-- **HTT Remark 6.5.1.6** (printed p. 660), for `n ≥ 1`, as an isomorphism of groups. Let
`(t, b)` be the homotopy group `πₙ₊₁(X)` of a space `X` in the sense of HTT Definition 6.5.1.1, and
let `q` be a limit cone which gives the cotensor of `X` by the sphere. There are a structure of a
group object on `t`, a `0`-truncation `τ` from the cotensor to `t` which is a homomorphism, and a
`0`-truncation `σ`, the composite of `τ` with the comparison from the function complex, such that
`b` is the unit of `t` and the following holds for every point `x` of `X` and every pullback functor
`P` along `x`. The set of path components of `x^* t` has a group structure whose multiplication is
induced by the one of `t` and whose unit is given by `b`, and the bijection from the simplicial
homotopy group `πₙ₊₁(X, x)` to it which is determined by `σ` is an isomorphism of groups. By
`existsUnique_group_fibreComponents` there is only one such group structure on the fibre. -/
theorem IsSphereHomotopyGroup.exists_mulEquiv_simplicialHomotopyGroup
    {k : (∂Δ[n + 1 + 1] : SSet.{u + 1}) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id (spaces.ofKan X))) t}
    (hb : IsSphereHomotopyGroup (n + 1) k b) :
    letI := X.property
    letI := sphereEvaluationGrpObj hq hlim
    ∃ (_ : GrpObj (HomotopyCategory.mk t))
      (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) t)
      (σ : Edge (sphereVertex X (n + 1)) t)
      (hσ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm σ.edge)),
      IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge) ∧
      IsMonHom (homMk τ) ∧ homMk b = toUnit _ ≫ η[HomotopyCategory.mk t] ∧
      homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ ∧
      ∀ (x : X.obj _⦋0⦌) (P : SlicePullback (SSet.const (spaces.ofKan onePointSpace.{u}))
          (SSet.const (spaces.ofKan X))
            (SSet.yonedaEquiv.symm (spacesEdgeOfHom (pointHom x)).edge)),
        ∃ _ : Group ((fibreComponentsFunctor P).obj (HomotopyCategory.mk t)),
          (∀ c, (fibreComponentsFunctor P).map μ[HomotopyCategory.mk t] c =
            (fibreComponentsFunctor P).map (fst _ _) c *
              (fibreComponentsFunctor P).map (snd _ _) c) ∧
          (∀ c, (fibreComponentsFunctor P).map (homMk b) c = 1) ∧
          ∃ E : SimplicialHomotopyGroup X.obj (n + 1) x ≃*
              (fibreComponentsFunctor P).obj (HomotopyCategory.mk t),
            ∀ g, E g = simplicialHomotopyGroupEquiv P hσ g := by
  let := X.property
  let := sphereEvaluationGrpObj hq hlim
  obtain ⟨G, τ, hτ, hG, hη⟩ := hb.exists_grpObj isInfinityTopos_spaces hq hlim
  obtain ⟨σ, hστ⟩ : ∃ σ : Edge (sphereVertex X (n + 1)) t,
      homMk σ = sphereCotensorComparison hq hlim ≫ homMk τ := SliceClassification.exists_homMk_eq _
  have hσ := isLocalizationMorphism_of_sphereCotensorComparison hq hlim hστ hτ
  refine ⟨G, τ, σ, hσ, hτ, hG, hη, hστ, fun x P ↦ ?_⟩
  obtain ⟨M, hM, -⟩ := existsUnique_group_fibreComponents P (HomotopyCategory.mk t)
  exact ⟨M, hM, map_eq_one_of_corepresentableBy (fibreComponentsCorepresentableBy P) hM hη,
    { fibreHomotopyGroupEquiv P hσ with
      map_mul' := simplicialHomotopyGroupEquiv_mul P hq hlim hG hστ hσ hM }, fun _ ↦ rfl⟩

end

end

end HigherToposTheory
