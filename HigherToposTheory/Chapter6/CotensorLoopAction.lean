module

public import HigherToposTheory.Chapter6.MappingSpaceLoopTorsor
public import HigherToposTheory.Chapter6.SphereCotensorGroupObjects

/-!
# The action of the group object `x ^ S¹` on the slice

Let `x` be an object of a quasicategory `C` and `W = x ^ S¹ ⟶ x` the group object of the homotopy
category of the slice over `x`. A morphism `a : d ⟶ W` is an element of the fundamental group of the
space of morphisms from the source of `d` to `x`, and gives the endomorphism `sliceObjectLoop` of
`d`. The action has the properties which are used in `exists_iso_isMonHom_of_loop_action'`.

- `exists_cotensorLoopAction`: the action of the maps to `W` on the objects of the slice.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial MonObj

universe u

namespace HigherToposTheory

variable {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}

/-- **The action of `x ^ S¹` on the slice.** Let `W = x ^ S¹ ⟶ x` be the group object of the
homotopy category of the slice over `x`. The maps `d ⟶ W` act on every object `d` of the slice by
endomorphisms which are the identity on the source of `d`. The action is multiplicative and natural.
It is simply transitive on the morphisms from `d` to an object with final source, and transitive on
the morphisms `d ⟶ y` with a given image in the homotopy category of `C`. -/
theorem exists_cotensorLoopAction [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[2] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    letI := sphereEvaluationGrpObj (n := 0) hq hlim
    letI W := HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))
    letI p := mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    ∃ ρ : ∀ {d : (simplicialOvercategory
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}, (d ⟶ W) → (d ⟶ d),
      (∀ {d} (a b : d ⟶ W), ρ (a * b) = ρ a ≫ ρ b) ∧
      (∀ d, ρ (1 : d ⟶ W) = 𝟙 d) ∧
      (∀ {d} (a : d ⟶ W), p.map (ρ a) = 𝟙 _) ∧
      (∀ {d d'} (f : d' ⟶ d) (a : d ⟶ W), ρ (f ≫ a) ≫ f = f ≫ ρ a) ∧
      (∀ {d} {v : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
        (_ : IsFinal C ((simplicialOvercategoryProjection _).app (op ⦋0⦌) v))
        (o : d ⟶ HomotopyCategory.mk v), Function.Bijective fun a : d ⟶ W ↦ ρ a ≫ o) ∧
      (∀ {d y} (h h' : d ⟶ y), p.map h = p.map h' → ∃ a : d ⟶ W, h' = ρ a ≫ h) := by
  have : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let _ := sphereEvaluationGrpObj (n := 0) hq hlim
  have hb (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :=
    bijective_sphereEvaluationHom (n := 0) (d := d) hq hlim
  let ρ {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory}
      (a : d ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))) : d ⟶ d :=
    sliceObjectLoop (HomotopyCategory.objEquiv d)
      ((Equiv.ofBijective _ (hb (HomotopyCategory.objEquiv d))).symm a)
  have hρ {d} (a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d)) :
      ρ (sphereEvaluationHom d hq hlim a) = sliceObjectLoop d a :=
    congrArg (sliceObjectLoop d) ((Equiv.ofBijective _ (hb d)).symm_apply_apply a)
  have hρ_mul {d} (a b : d ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex 1))) :
      ρ (a * b) = ρ a ≫ ρ b := by
    induction d with | _ d
    obtain ⟨a, rfl⟩ := (hb d).2 a
    obtain ⟨b, rfl⟩ := (hb d).2 b
    refine (congrArg ρ (sphereEvaluationHom_mul hq hlim a b).symm).trans ?_
    rw [hρ, hρ, hρ, sliceObjectLoop_mul]
  refine ⟨ρ, hρ_mul, fun d ↦ ?_, fun {d} a ↦ ?_, fun {d d'} f a ↦ ?_, fun {d v} hv o ↦ ?_,
    fun {d y} h h' H ↦ ?_⟩
  · induction d with | _ d
    have h₁ := sphereEvaluationHom_mul hq hlim
      (1 : SimplicialHomotopyGroup (sliceObjectMaps d) (0 + 1) (sliceObjectPoint d)) 1
    rw [mul_one] at h₁
    exact (congrArg ρ (mul_eq_left.1 h₁.symm).symm).trans ((hρ 1).trans (sliceObjectLoop_one d))
  · induction d with | _ d
    obtain ⟨a, rfl⟩ := (hb d).2 a
    exact (congrArg (mapHomotopyCategory _).map (hρ a)).trans (map_projection_sliceObjectLoop d a)
  · induction d with | _ d
    induction d' with | _ d'
    obtain ⟨f, rfl⟩ : ∃ e : Edge d' d, homMk e = f :=
      LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    obtain ⟨a, rfl⟩ := (hb d).2 a
    obtain ⟨φ, hφ, h₁, h₂⟩ := exists_sliceObjectLoop_comp f
    exact (congrArg (· ≫ homMk f) ((congrArg ρ (h₁ hq hlim a)).trans (hρ _))).trans
      ((h₂ a).trans (congrArg (homMk f ≫ ·) (hρ a).symm))
  · induction d with | _ d
    have h := bijective_sliceObjectLoop_comp hv o
    refine (Function.Bijective.of_comp_iff _ (hb d)).1 ?_
    refine (congrArg Function.Bijective (funext fun a ↦ ?_)).mpr h
    exact congrArg (· ≫ o) (hρ a)
  · induction d with | _ d
    induction y with | _ y
    obtain ⟨a, ha⟩ := exists_sliceObjectLoop_comp_eq h h' H
    exact ⟨sphereEvaluationHom d hq hlim a, ha.trans (congrArg (· ≫ h) (hρ a).symm)⟩

end HigherToposTheory
