module

public import HigherToposTheory.Chapter6.ConstantConeMappingSets
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter2.OvercategoryRightFibration

/-!
# The evaluation of the sphere cotensor is a group object

Let `x` be an object of a quasicategory `C`, and let `q` be a limit cone on the constant diagram at
`x` of shape `Sⁿ`, with `n > 0`. Then `x ^ Sⁿ ⟶ x` is a group object of the homotopy category of the
slice over `x`. This is a step of the construction of the group structure on `πₙ(x)` in the text
after HTT Definition 6.5.1.1.

- `sphereEvaluationGrpObj`: the group object. By the Yoneda lemma it is given by the group structure
  on the maps from each `d : y ⟶ x`, which are the homotopy group `πₙ(Map(y, x), d)` by
  `bijective_sphereEvaluationHom`.
- `sphereEvaluationHom_mul`: the bijection is a group homomorphism. This determines the group
  object.
- `homMk_constantPoint_eq`: the unit is the constant map `x ⟶ x ^ Sⁿ`.
- `isCommMonObj_sphereEvaluation`: the group object is commutative for `n > 1`.

HTT uses the comultiplication, a map from the sphere to a wedge of two spheres. We use the group
structure on simplicial homotopy groups instead. The two are compared in
`HigherToposTheory.Chapter7.SphereComultiplication`.

The results hold for every choice of finite products `[CartesianMonoidalCategory _]` in the homotopy
category of the slice.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
  {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}

/-- For `n > 0`, the bijection from the homotopy group `πₙ(Map(y, x), d)` to the homotopy classes of
maps from `d : y ⟶ x` to `x ^ Sⁿ ⟶ x`, see `bijective_sphereEvaluationHom`. -/
def sphereEvaluationEquiv
    (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d) ≃
      (HomotopyCategory.mk d ⟶
        HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :=
  Equiv.ofBijective (sphereEvaluationHom d hq hlim) (bijective_sphereEvaluationHom hq hlim)

@[simp]
theorem sphereEvaluationEquiv_apply
    (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (a : SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d)) :
    sphereEvaluationEquiv d hq hlim a = sphereEvaluationHom d hq hlim a := by rfl

/-- The group structure on the set of maps from an object `Z` of the slice to the evaluation
`x ^ Sⁿ⁺¹ ⟶ x`, transported from the homotopy group of a space of morphisms. -/
@[instance_reducible]
def sphereEvaluationGroup (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (Z : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory) :
    Group (Z ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :=
  (sphereEvaluationEquiv (HomotopyCategory.objEquiv Z) hq hlim).symm.group

private theorem sphereEvaluationGroup_mul (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q)
    (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) (a b) :
    letI := sphereEvaluationGroup hq hlim (HomotopyCategory.mk d)
    sphereEvaluationHom d hq hlim (a * b) =
      sphereEvaluationHom d hq hlim a * sphereEvaluationHom d hq hlim b := by
  let e := sphereEvaluationEquiv d hq hlim
  change e (a * b) = e (e.symm (e a) * e.symm (e b))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem comp_sphereEvaluationGroup_mul (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q)
    {Z Z' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
    (f : Z' ⟶ Z) (a b : Z ⟶ HomotopyCategory.mk (cotensorEvaluation q hq
      (boundaryLastVertex (n + 1)))) :
    letI := sphereEvaluationGroup hq hlim
    f ≫ (a * b) = (f ≫ a) * (f ≫ b) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  induction Z using HomotopyCategory.rec with | mk d => ?_
  induction Z' using HomotopyCategory.rec with | mk d' => ?_
  obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq f
  obtain ⟨φ, hφ, h⟩ := exists_homMk_comp_sphereEvaluationHom f
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 b
  rw [← sphereEvaluationGroup_mul, h, h, h, ← sphereEvaluationGroup_mul,
    SimplicialHomotopyGroup.map_mul]

/-- The presheaf of groups on the homotopy category of the slice which is represented by the
evaluation `x ^ Sⁿ⁺¹ ⟶ x`. -/
private def sphereEvaluationPresheaf (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) :
    (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategoryᵒᵖ ⥤
      GrpCat.{u} where
  obj Z := letI := sphereEvaluationGroup hq hlim Z.unop; GrpCat.of (Z.unop ⟶ _)
  map {Z Z'} f :=
    letI := sphereEvaluationGroup hq hlim
    GrpCat.ofHom (MonoidHom.mk' (fun a ↦ f.unop ≫ a)
      (comp_sphereEvaluationGroup_mul hq hlim f.unop))
  map_id Z := by
    refine ConcreteCategory.hom_ext (C := GrpCat.{u}) _ _ fun a ↦ ?_
    exact Category.id_comp (show Z.unop ⟶ HomotopyCategory.mk (cotensorEvaluation q hq _) from a)
  map_comp f g := by
    refine ConcreteCategory.hom_ext (C := GrpCat.{u}) _ _ fun a ↦ ?_
    exact Category.assoc g.unop f.unop
      (show _ ⟶ HomotopyCategory.mk (cotensorEvaluation q hq _) from a)

private def sphereEvaluationRepresentableBy (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) : (sphereEvaluationPresheaf hq hlim ⋙ forget _).RepresentableBy
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

section GroupObject

variable [CartesianMonoidalCategory
  (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]

/-- **The group object `x ^ Sⁿ⁺¹ ⟶ x`** of the homotopy category of the slice over `x`. The group
structure on the maps from `d : y ⟶ x` is the one of `πₙ₊₁(Map(y, x), d)`, see
`sphereEvaluationHom_mul`. -/
@[instance_reducible]
def sphereEvaluationGrpObj (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q) :
    GrpObj (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :=
  GrpObj.ofRepresentableBy _ _ (sphereEvaluationRepresentableBy hq hlim)

/-- The bijection from `πₙ₊₁(Map(y, x), d)` to the maps from `d` to the group object
`x ^ Sⁿ⁺¹ ⟶ x` is a group homomorphism. -/
theorem sphereEvaluationHom_mul (hq : simplicialJoinInr _ _ ≫ q = SSet.const x)
    (hlim : IsLimitDiagram q)
    {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (a b) :
    letI := sphereEvaluationGrpObj hq hlim
    sphereEvaluationHom d hq hlim (a * b) =
      sphereEvaluationHom d hq hlim a * sphereEvaluationHom d hq hlim b := by
  let := sphereEvaluationGrpObj hq hlim
  refine (sphereEvaluationGroup_mul hq hlim d a b).trans ?_
  exact (map_mul ((yonedaGrpObjIsoOfRepresentableBy _ _
    (sphereEvaluationRepresentableBy hq hlim)).hom.app (op (HomotopyCategory.mk d))).hom _ _).symm

/-- The unit of the group object is the constant map `x ⟶ x ^ Sⁿ⁺¹`. -/
theorem homMk_constantPoint_eq
    {κ : simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (h : IsConstantConeMorphism x q κ) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj h.inr_comp_target hlim
    homMk (h.constantPoint (boundaryLastVertex (n + 1))) =
      toUnit (HomotopyCategory.mk (overcategoryVertex (Edge.id x))) ≫
        η[HomotopyCategory.mk (cotensorEvaluation q h.inr_comp_target
          (boundaryLastVertex (n + 1)))] := by
  let := sphereEvaluationGrpObj h.inr_comp_target hlim
  rw [← sphereEvaluationHom_one h hlim, ← Hom.one_def]
  have h₁ := sphereEvaluationHom_mul h.inr_comp_target hlim
    (d := overcategoryVertex (Edge.id x)) 1 1
  rw [one_mul] at h₁
  exact mul_eq_left.1 h₁.symm

/-- The group object `x ^ Sⁿ ⟶ x` is commutative for `n > 1`. Here the sphere is `Sⁿ⁺²`. -/
theorem isCommMonObj_sphereEvaluation [BraidedCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj hq hlim
    IsCommMonObj
      (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1 + 1)))) := by
  let := sphereEvaluationGrpObj hq hlim
  refine (isCommMonObj_iff_isMulCommutative _).2 fun Z ↦ ⟨⟨fun a b ↦ ?_⟩⟩
  induction Z using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq hlim).2 b
  rw [← sphereEvaluationHom_mul, ← sphereEvaluationHom_mul, mul_comm]

end GroupObject

end

end HigherToposTheory
