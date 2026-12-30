module

import HigherToposTheory.Chapter4.WeakExponentialLimit.PointwiseSymmetricUnit

/-!
The top vertex of the walking arrow, as a functor from the point, is a right
adjoint whose pointwise units move with the vertex: the nondegenerate edge
`0 ⟶ 1` at the bottom vertex and the identity at the top vertex. The
pointwise criterion turns these edges into a left adjoint. The bottom vertex
has no pointwise unit at the top vertex, since the walking arrow has no edge
`1 ⟶ 0`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

namespace PointwiseUnitCriterionExamples

noncomputable section

private abbrev C := nerve (Fin 2)
private abbrev D := nerve (Fin 1)

private theorem collapse_gc :
    GaloisConnection (fun _ : Fin 2 ↦ (0 : Fin 1)) (fun _ : Fin 1 ↦ (1 : Fin 2)) :=
  fun a _ ↦ iff_of_true (Fin.zero_le _) (Fin.le_last a)

private abbrev collapse : C ⟶ D := nerveMap collapse_gc.monotone_l.functor
private abbrev top : D ⟶ C := nerveMap collapse_gc.monotone_u.functor
private abbrev bottom : D ⟶ C :=
  nerveMap (show Monotone (fun _ : Fin 1 ↦ (0 : Fin 2)) from fun _ _ _ ↦ le_rfl).functor

private abbrev point (a : Fin 2) : C _⦋0⦌ := nerveEquiv.symm a

/-- The edge from a vertex to the top vertex. -/
private def unitEdge (a : Fin 2) :
    Edge (point a) (top.app (op ⦋0⦌) (collapse.app (op ⦋0⦌) (point a))) :=
  nerve.homEquiv.symm (homOfLE (Fin.le_last a))

private theorem isPointwiseUnit_unitEdge (a : Fin 2) : IsPointwiseUnit top (unitEdge a) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (WeakExponentialLimit.isQuasicategoryLeftAdjoint_nerve_poset collapse_gc.adjunction)
  rw [show unitEdge a = η.component (point a) from
    nerve.homEquiv.injective (Subsingleton.elim _ _)]
  exact η.isPointwiseUnit_component hη _

/-- The unit at the bottom vertex is not an identity, while the unit at the
top vertex is. These edges alone give the top vertex a left adjoint. -/
example : point 0 ≠ top.app (op ⦋0⦌) (collapse.app (op ⦋0⦌) (point 0)) ∧
    point 1 = top.app (op ⦋0⦌) (collapse.app (op ⦋0⦌) (point 1)) ∧
    (∀ a, IsPointwiseUnit top (unitEdge a)) ∧
    ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f top := by
  refine ⟨fun h ↦ ?_, nerveEquiv.injective rfl, isPointwiseUnit_unitEdge,
    exists_leftAdjoint_of_forall_exists_isPointwiseUnit top fun x ↦ ?_⟩
  · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg nerveEquiv h)
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    exact ⟨_, unitEdge a, isPointwiseUnit_unitEdge a⟩

/-- The bottom vertex has no pointwise unit at the top vertex. -/
example : ¬ ∃ (y : D _⦋0⦌) (e : Edge (point 1) (bottom.app (op ⦋0⦌) y)),
    IsPointwiseUnit bottom e := by
  rintro ⟨y, e, -⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv e))

end

end PointwiseUnitCriterionExamples

namespace PointwiseSymmetricUnitExamples

open CategoryTheory HigherToposTheory HigherToposTheory.WeakExponentialLimit
open CartesianMonoidalCategory LeanFormalizations.Quasicategories MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

/-- The pointwise cylinders ask for one edge per object and no global unit.
The cylinders of a global unit transformation provide them. -/
example {C : SSet.{u}} [C.Quasicategory] {mul : C ⊗ C ⟶ C} (F : ProductAdjointFamily mul)
    (x : C _⦋0⦌)
    (η : AdjunctionUnitTransformation (oppositeExponential (F.exponential x)) (F.exponential x))
    (h : ∀ (a : C _⦋0⦌) (b : C.op _⦋0⦌),
      let r := F.exponential x
      let l := oppositeExponential r
      ∃ (f : twistedArrowFiber (l.app (op ⦋0⦌) a) b ⟶ twistedArrowFiber a (r.app (op ⦋0⦌) b))
        (H : twistedArrowFiber (l.app (op ⦋0⦌) a) b ⊗ Δ[1] ⟶ twistedArrow C),
        HasSimplicialHomotopyInverse f ∧
        H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm (η.component a).edge ∧
        H ≫ twistedArrowTarget C = SSet.const (opObjEquiv.symm (r.app (op ⦋0⦌) b)) ∧
        SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _ ∧
        SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
          Functor.whiskerLeft twistedArrowOrdinal.op r) :
    ∀ a : C _⦋0⦌, ∃ (y : C.op _⦋0⦌) (e : Edge a ((F.exponential x).app (op ⦋0⦌) y)),
      ∀ b : C.op _⦋0⦌,
        ∃ (f : twistedArrowFiber y b ⟶
            twistedArrowFiber a ((F.exponential x).app (op ⦋0⦌) b))
          (H : twistedArrowFiber y b ⊗ Δ[1] ⟶ twistedArrow C),
          HasSimplicialHomotopyInverse f ∧
          H ≫ twistedArrowSource C = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge ∧
          H ≫ twistedArrowTarget C =
            SSet.const (opObjEquiv.symm ((F.exponential x).app (op ⦋0⦌) b)) ∧
          SSet.ι₀ ≫ H = f ≫ twistedArrowFiberInclusion _ _ ∧
          SSet.ι₁ ≫ H = twistedArrowFiberInclusion _ _ ≫
            Functor.whiskerLeft twistedArrowOrdinal.op (F.exponential x) :=
  fun a ↦ ⟨_, η.component a, h a⟩

end PointwiseSymmetricUnitExamples
