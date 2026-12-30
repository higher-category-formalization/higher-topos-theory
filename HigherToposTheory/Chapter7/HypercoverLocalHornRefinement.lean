module

public import HigherToposTheory.Chapter7.BoundedSplitHypercover
public import HigherToposTheory.Chapter7.LocalHornLifting

/-!
# Common bounded split refinement for a local horn problem

Given a local fibration and a square with finite anodyne parameter, every boundary problem for
the actual relative lift object is locally solvable. The bounded split family then gives one
strict refinement of that object and of any finite family of prescribed stages. The resulting
lift has the original prescribed restriction and target on the same refinement of the source.

This uses the local lifting mechanism of
[Dugger–Hollander–Isaksen, §§3 and 5](https://arxiv.org/abs/math/0205027), for the hypercover
prerequisite to HTT Example 7.1.6.9(2).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.HypercoverFiniteRefinement

open StrictLocalLifting BoundedSplitHypercover

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
  {X : C} {U F G : Cᵒᵖ ⥤ SSet.{u}} {K L : SSet.{u}} {i : K ⟶ L} {f : F ⟶ G}

/-- The relative lift object for a finite anodyne parameter and a local fibration
has strict local boundary lifts over the original source. -/
theorem strictLocalAcyclic_refinementProj_of_localHornLifts [Mono i] [L.Finite]
    (hi : anodyneExtensions i) (hf : LocalHornLifts J f)
    (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot) :
    StrictLocalAcyclic J (refinementProj top bot w) := by
  apply strictLocalAcyclic_refinementProj_of_localLift J top bot w
  intro n
  have hRange : anodyneExtensions (Subcomplex.range i).ι :=
    (anodyneExtensions.cancel_left_of_respectsIso (Subcomplex.toRange i) _).1 hi
  exact localLift_finite_anodyne J hf _ (anodyneExtensions_unionProd_ι _ _ hRange)

/-- One member of the actual bounded split family solves the finite relative horn problem
and refines all the prescribed augmentations over the same represented object. -/
theorem exists_common_representative_anodyne_lift [Mono i] [L.Finite]
    (p : U ⟶ representableSSet X) (hp : StrictLocalAcyclic J p)
    (hi : anodyneExtensions i) (hf : LocalHornLifts J f)
    (top : presheafTensor U K ⟶ F) (bot : presheafTensor U L ⟶ G)
    (w : top ≫ f = presheafTensorMapRight U i ≫ bot)
    {n : ℕ} (V : Fin n → (Cᵒᵖ ⥤ SSet.{u})) (q : ∀ k, V k ⟶ representableSSet X)
    (hq : ∀ k, StrictLocalAcyclic J (q k)) :
    ∃ (j : Index J X) (r : family J X j ⟶ U) (ℓ : presheafTensor (family J X j) L ⟶ F),
      r ≫ p = j.val.aug ∧
      presheafTensorMapRight (family J X j) i ≫ ℓ = presheafTensorMapLeft r K ≫ top ∧
      ℓ ≫ f = presheafTensorMapLeft r L ≫ bot ∧
      ∀ k, ∃ v : family J X j ⟶ V k, v ≫ q k = j.val.aug := by
  let B := refinementObject top bot w
  let π : B ⟶ U := refinementProj top bot w
  have hπ := strictLocalAcyclic_refinementProj_of_localHornLifts J hi hf top bot w
  let W : Fin (n + 1) → (Cᵒᵖ ⥤ SSet.{u}) := Fin.cases B V
  let aug : ∀ k, W k ⟶ representableSSet X := Fin.cases (π ≫ p) q
  have haug (k) : StrictLocalAcyclic J (aug k) := by
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · exact hπ.comp hp
    · exact hq k
  obtain ⟨j, hj⟩ := exists_common_representative_refinement J X W aug haug
  obtain ⟨s, hs⟩ := hj 0
  have hs' : s ≫ (π ≫ p) = j.val.aug := hs
  refine ⟨j, s ≫ π, liftOfMap top bot w s, (Category.assoc _ _ _).trans hs',
    (liftOfMap_spec top bot w s).1, (liftOfMap_spec top bot w s).2, fun k ↦ hj k.succ⟩

end HigherToposTheory.HypercoverFiniteRefinement
